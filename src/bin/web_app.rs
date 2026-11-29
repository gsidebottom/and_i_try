#![allow(clippy::type_complexity)]

use axum::{
    extract::{Json, Query, State},
    http::Method,
    routing::{delete, get, post},
    Router,
};
use and_i_try::matrix::{PathClassificationHandle, Matrix, Lit};
use and_i_try::jqlib::{split_file, join_file, split_boxes, join_boxes, resolve_preamble, resolve_lib_order, parse_box_decl, box_formula, box_negation_formula};
use and_i_try::boxes::compile::{compile_box, Table};
use and_i_try::boxes::expand::{expand_box_calls_with, atomize_box_calls_with, family_of, Arg, BoxCall, BoxSig};
use and_i_try::boxes::compile::{compile_box_polarity, compile_box_by_join, ArgBinding, MinimizeBudget};
use and_i_try::boxes::controller::{BoxAwareController, BoxTables, CallBoxes};
use and_i_try::boxes::TableBox;
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, path::PathBuf, sync::{Arc, Mutex}};
use tower_http::cors::{Any, CorsLayer};
use xq::{module_loader::PreludeLoader, run_query, Value as XqValue};

// ── App state ─────────────────────────────────────────────────────────────────

#[derive(Clone, Serialize)]
struct JqLibEntry {
    path:    String,
    name:    String,
    /// Other `.jq` files this library depends on.  Each entry is a filename
    /// in `lib/` (same form the loader accepts).  Resolved transitively and
    /// deduplicated when building a jq preamble; see [`resolve_preamble`].
    deps:    Vec<String>,
    /// Library source code (no dep header, no tests).
    content: String,
    /// Saved test filter.  Empty string if there are no tests.
    tests:   String,
    /// Box declarations (`name(p1;p2;…) [expose …]`) from the `# === boxes ===`
    /// block, kept out of `content`; compiled on load and on save.
    boxes:   Vec<String>,
}

const PREFIX_DETAIL_LIMIT: usize = 1000;

/// A deduplicated cover group: one unique complementary pair with stats about
/// how many path prefixes it covers.
#[derive(Clone, Default, Serialize)]
struct CoverGroup {
    pair: (Vec<usize>, Vec<usize>),
    count: usize,
    prefix_length_min: usize,
    prefix_length_max: usize,
    /// Full prefix position arrays — only populated when total prefix count ≤ PREFIX_DETAIL_LIMIT.
    prefixes: Vec<Vec<Vec<usize>>>,
}

fn pair_key(pair: &(Vec<usize>, Vec<usize>)) -> String {
    format!("{}|{}", pair.0.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","),
                     pair.1.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
}


/// Snapshot of an in-progress classify job (shared by valid, satisfiable, paths).
#[derive(Default, Clone)]
struct ClassifySnapshot {
    uncovered_paths:          Vec<String>,
    uncovered_path_positions: Vec<Vec<Vec<usize>>>,
    cover_groups:             Vec<CoverGroup>,
    group_map:                HashMap<String, usize>,
    total_prefix_count:       usize,
    classified_count:         f64,
    hit_limit:                bool,
    /// Set when preprocessing reduced the search target to a constant
    /// — `Some("TRUE")` for `Prod([])` (preprocessing alone proved
    /// the search target valid, i.e. the formula's question was
    /// answered without any matrix-method search) or `Some("FALSE")`
    /// for `Sum([])` (proved unsat).  `None` otherwise.  The UI uses
    /// this to display a message like "Preprocessing covered every
    /// path in the original matrix" when there are no concrete covers
    /// from the search to show.
    preprocessed_to:          Option<String>,
}

struct ClassifyJob {
    /// Incremented by every start; a drainer only writes while its own
    /// generation is current, so a job cancelled and replaced (its search
    /// may still be winding down) never overwrites its successor's state.
    generation: u64,
    snapshot: ClassifySnapshot,
    total_path_count:         f64,
    start_time:               Option<std::time::Instant>,
    /// Elapsed seconds frozen when the job finished (status reads it instead of the clock).
    finished_secs:            Option<f64>,
    cancel:   Option<PathClassificationHandle>,
    running:  bool,
    error:    Option<String>,
    is_complement: bool,
    /// Set to `true` when the job's search ran on a preprocessed NNF
    /// rather than the matrix's raw `nnf` / `nnf_complement`.  Cover
    /// pairs and path positions in `snapshot` are already translated
    /// back to original-NNF positions so the UI can render them on
    /// the original formula's diagram; this flag is informational
    /// (e.g. for the cover-group display to label lemma covers).
    preprocessed: bool,
    /// A note from hydra's structure stages (`hydra_then_boxes`): the stage
    /// that decided the job, or — while the box search runs — a numeric
    /// verdict the search is asked to prove.
    solved_by: Option<String>,
}

impl Default for ClassifyJob {
    fn default() -> Self {
        Self {
            generation: 0,
            snapshot: ClassifySnapshot::default(),
            cancel: None,
            running: false,
            error: None,
            is_complement: false,
            preprocessed: false,
            solved_by: None,
            total_path_count: 0.0,
            start_time: None,
            finished_secs: None,
        }
    }
}

/// State for a CaDiCaL solver job.
#[derive(Default, Clone, Serialize)]
struct CaDiCaLJobResult {
    /// The assignment (if any). Each entry is [var_index, neg_bool].
    assignment:      Option<Vec<(u32, bool)>>,
    /// The variable names the indices refer to (the expanded formula's,
    /// constants excluded) — the client must not rebuild this order itself.
    vars:            Vec<String>,
    /// Learned clauses as raw cadical literal vectors.
    learned_clauses: Vec<Vec<i32>>,
    elapsed_secs:    f64,
}

#[derive(Default)]
struct CaDiCaLJob {
    result:   Option<CaDiCaLJobResult>,
    cancel:   Option<PathClassificationHandle>,
    running:  bool,
    error:    Option<String>,
}


#[derive(Serialize)]
struct CaDiCaLStatusResponse {
    result:       Option<CaDiCaLJobResult>,
    running:      bool,
    error:        Option<String>,
}

#[derive(Clone)]
struct AppState {
    jq_libs:     Arc<Mutex<Vec<JqLibEntry>>>,
    /// Boxes compiled from the `# === boxes ===` declarations of the loaded
    /// libraries and of the libraries they depend on.
    compiled_boxes: Arc<Mutex<Vec<CompiledBox>>>,
    /// Per library whose boxes were compiled (loaded, or pulled in as a
    /// dependency): the source key they were compiled from and the statuses;
    /// see [`ensure_boxes_compiled`].
    compiled_libs: Arc<Mutex<HashMap<String, CompiledLib>>>,
    server_root: PathBuf,
    valid_job:   Arc<Mutex<ClassifyJob>>,
    sat_job:     Arc<Mutex<ClassifyJob>>,
    paths_job:   Arc<Mutex<ClassifyJob>>,
    cadical_valid_job: Arc<Mutex<CaDiCaLJob>>,
    cadical_sat_job:   Arc<Mutex<CaDiCaLJob>>,
}


/// Expand box calls (`name(a, b, …)`) against the compiled boxes.  Every
/// formula-taking handler runs this first, so the backends and the client's
/// live parser agree on what a formula with boxes means.
fn expand_formula(state: &AppState, formula: &str) -> Result<String, String> {
    let store = state.compiled_boxes.lock().unwrap().clone();
    expand_box_calls_with(formula, &|name| store.iter().find(|b| b.name == name).map(|b| BoxSig {
        params: b.table.params.clone(), internals: b.internals.clone(), formula: b.formula.clone(),
    }), &|name| unknown_box_hint(state, name))
}

/// The library whose boxes were compiled (loaded, or a dependency) that
/// declares box `name`, with the declaration's compile error if it failed.
fn declaring_compiled_lib(state: &AppState, name: &str) -> Option<(String, Option<String>)> {
    let declares = |decls: &[String]| decls.iter().any(|d| parse_box_decl(d).is_ok_and(|b| b.name == name));
    let libs = state.jq_libs.lock().unwrap().clone();
    let compiled = state.compiled_libs.lock().unwrap().clone();
    let mut paths: Vec<&String> = compiled.keys().collect();
    paths.sort();
    for path in paths {
        let c = &compiled[path];
        let declared = libs.iter().find(|l| &l.path == path).map(|l| declares(&l.boxes))
            .unwrap_or_else(|| c.statuses.iter().any(|st| st["name"] == name));
        if declared {
            let error = c.statuses.iter().find(|st| st["name"] == name).and_then(|st| st["error"].as_str()).map(String::from);
            return Some((path.clone(), error));
        }
    }
    None
}

/// Why `name` is not a compiled box, when the server can tell: declared in a
/// loaded library whose compile failed, or declared in a library file that
/// is neither loaded nor a dependency of a loaded one.
fn unknown_box_hint(state: &AppState, name: &str) -> Option<String> {
    let declares = |decls: &[String]| decls.iter().any(|d| parse_box_decl(d).is_ok_and(|b| b.name == name));
    // A library whose boxes were compiled (loaded or dependency): its statuses say why.
    if let Some((path, error)) = declaring_compiled_lib(state, name) {
        return Some(match error {
            Some(e) => format!("declared in {path}, but it did not compile: {e}"),
            None => format!("declared in {path}, but not compiled — reload the library"),
        });
    }
    // Otherwise a library on disk that nothing loaded depends on.
    let compiled = state.compiled_libs.lock().unwrap().clone();
    let lib_dir = state.server_root.join("lib");
    let mut files: Vec<String> = std::fs::read_dir(&lib_dir).ok()?.filter_map(|e| e.ok())
        .filter_map(|e| e.file_name().into_string().ok()).filter(|n| n.ends_with(".jq")).collect();
    files.sort();
    for file in files {
        if compiled.contains_key(&file) { continue; }
        let Ok(raw) = std::fs::read_to_string(lib_dir.join(&file)) else { continue };
        let (_deps, content, _tests) = split_file(&raw);
        let (_content, decls) = split_boxes(&content);
        if declares(&decls) {
            return Some(format!("declared in {file}, which is not loaded — load it, or list it in the deps of the library that uses it"));
        }
    }
    None
}


/// A formula's box calls turned into atoms, with the compiled boxes they name.
#[derive(Clone)]
struct BoxContext {
    calls: Vec<BoxCall>,
    boxes: HashMap<String, CompiledBox>,
}

/// Atomize the box calls of `formula` (`BOXCALL_k` per call) and collect the
/// compiled boxes involved.  Returns the atomized text and the context.
fn build_box_context(state: &AppState, formula: &str) -> Result<(String, BoxContext), String> {
    let store = state.compiled_boxes.lock().unwrap().clone();
    let at = atomize_box_calls_with(formula, &|name| store.iter().find(|b| b.name == name).map(|b| BoxSig {
        params: b.table.params.clone(), internals: b.internals.clone(), formula: b.formula.clone(),
    }), &|name| unknown_box_hint(state, name))?;
    let mut boxes = HashMap::new();
    for c in &at.calls {
        if !boxes.contains_key(&c.name) {
            let cb = store.iter().find(|b| b.name == c.name).cloned().ok_or_else(|| format!("unknown box `{}`", c.name))?;
            boxes.insert(c.name.clone(), cb);
        }
    }
    Ok((at.text, BoxContext { calls: at.calls, boxes }))
}

/// Variable ids for a box-aware run: the atomized formula's variables plus
/// fresh ids for call arguments that occur only inside calls.
struct VarAlloc { index: HashMap<String, u32>, names: Vec<String> }
impl VarAlloc {
    fn new(m: &Matrix) -> VarAlloc { VarAlloc { index: m.ast.var_index.clone(), names: m.ast.vars.clone() } }
    fn id(&mut self, name: &str) -> u32 {
        if let Some(&i) = self.index.get(name) { return i; }
        let i = self.names.len() as u32;
        self.names.push(name.to_string());
        self.index.insert(name.to_string(), i);
        i
    }
    /// One binding per table column: the call's argument for the column's
    /// family, with the column's subscript carried over (`a_3` bound to `x`
    /// is `x_3`; a constant applies to every member).
    fn bind_columns(&mut self, table: &Table, args: &[Arg]) -> Result<Vec<ArgBinding>, String> {
        let mut out = Vec::with_capacity(table.vars.len());
        for col in &table.vars {
            let fi = family_of(col, &table.params).ok_or_else(|| format!("{}: column {col} belongs to no parameter", table.name))?;
            let a = args.get(fi).ok_or_else(|| format!("{}: no argument for {}", table.name, table.params[fi]))?;
            out.push(match a {
                Arg::Const(b) => ArgBinding::Const(*b),
                Arg::Var { name, neg } => {
                    let suffix = &col[table.params[fi].len()..];
                    ArgBinding::Var { id: self.id(&format!("{name}{suffix}")), neg: *neg }
                }
            });
        }
        Ok(out)
    }
}

/// Instantiate every call of `ctx` as a pair of row-tables over the problem's
/// variables (call arguments that occur only inside calls get fresh ids), and
/// relabel the atoms in `m.ast.vars` with the call text so path strings read
/// `full_adder(x,y,c_in,s,c_out)`.  Returns the tables, the extended variable
/// names, and the ids of the call-argument variables (for the witness).
fn build_box_tables(ctx: &BoxContext, m: &mut Matrix) -> Result<(BoxTables, Vec<String>, Vec<u32>), String> {
    let mut alloc = VarAlloc::new(m);
    let mut calls = Vec::new();
    let mut arg_vars: Vec<u32> = Vec::new();
    for call in &ctx.calls {
        let cb = ctx.boxes.get(&call.name).ok_or_else(|| format!("unknown box `{}`", call.name))?;
        let atom = *m.ast.var_index.get(&call.atom).ok_or_else(|| format!("internal: atom {} missing", call.atom))?;
        m.ast.vars[atom as usize] = call.label.clone();
        alloc.names[atom as usize] = call.label.clone();
        let b = alloc.bind_columns(&cb.table, &call.args)?;
        for a in &b { if let ArgBinding::Var { id, .. } = a && !arg_vars.contains(id) { arg_vars.push(*id); } }
        let pos = TableBox::new(cb.table.instantiate_args(&b)?);
        let neg = TableBox::new(cb.table_neg.as_ref()
            .ok_or_else(|| format!("box `{}`: negative table unavailable (too many columns?)", call.name))?
            .instantiate_args(&b)?);
        calls.push(CallBoxes { atom, pos, neg });
    }
    let nvars = alloc.names.len();
    Ok((BoxTables { calls, nvars, memo: std::sync::Mutex::new(None) }, alloc.names, arg_vars))
}

/// For an uncovered path of the collapsed matrix: the values of the call
/// arguments that are not on the path (display polarity), from the tables'
/// joint witness — `None` if the path is table-inconsistent (the search
/// already prunes those; this is the safety net).
fn box_witness(tables: Arc<BoxTables>, arg_vars: Vec<u32>) -> Arc<dyn Fn(&[Lit]) -> Option<Vec<Lit>> + Send + Sync> {
    Arc::new(move |path: &[Lit]| {
        let refs: Vec<&Lit> = path.iter().collect();
        let Some(asg) = BoxTables::assignment(&refs) else { return Some(Vec::new()) };
        let model = tables.witness(&asg)?;
        Some(arg_vars.iter().filter(|v| !asg.contains_key(v))
            .map(|&v| Lit { var: v, neg: model[v as usize] }).collect())
    })
}

#[derive(Deserialize)]
struct ExpandRequest { formula: String }

async fn expand_handler(State(state): State<AppState>, Json(req): Json<ExpandRequest>) -> Json<serde_json::Value> {
    match expand_formula(&state, &req.formula) {
        Ok(expanded) => Json(serde_json::json!({ "expanded": expanded })),
        Err(e) => Json(serde_json::json!({ "error": e })),
    }
}

// ── jq handlers ───────────────────────────────────────────────────────────────

#[derive(Deserialize)]
struct JqRequest {
    filter: String,
    /// If set, used as the library body of an ad-hoc override — typically
    /// the unsaved editor buffer.  Combined with `preamble_path` / `deps` to
    /// drive transitive dependency resolution.
    #[serde(default)]
    preamble: Option<String>,
    /// Virtual path for `preamble` when resolving dependencies.  Only used
    /// when `preamble` is set.  Defaults to `"__editor__"`.
    #[serde(default)]
    preamble_path: Option<String>,
    /// Dependencies declared by the editor buffer.  Resolved transitively
    /// the same way the loaded libraries' `deps` are.
    #[serde(default)]
    deps: Vec<String>,
}

#[derive(Serialize)]
struct JqResponse {
    results: Option<Vec<serde_json::Value>>,
    error:   Option<String>,
}

async fn jq_handler(
    State(state): State<AppState>,
    Json(req): Json<JqRequest>,
) -> Json<JqResponse> {
    // Build preamble: resolve transitive deps of the roots, pull each
    // library's content once.  Loaded libs contribute their in-memory
    // `content`; unknown deps are read from disk.  If an editor override is
    // supplied, inject it into the overrides map and seed it as a root.
    let libs = state.jq_libs.lock().unwrap().clone();
    let mut overrides: HashMap<String, (Vec<String>, String)> = HashMap::new();
    for lib in &libs {
        overrides.insert(lib.path.clone(), (lib.deps.clone(), lib.content.clone()));
    }

    let mut roots: Vec<String> = libs.iter().map(|l| l.path.clone()).collect();
    if let Some(body) = &req.preamble {
        let virt_path = req.preamble_path.clone().unwrap_or_else(|| "__editor__".into());
        overrides.insert(virt_path.clone(), (req.deps.clone(), body.clone()));
        // When the editor overrides a library already loaded, re-order roots so
        // the override appears last (its content wins without duplication).
        roots.retain(|p| p != &virt_path);
        roots.push(virt_path);
    }

    let preamble = match resolve_preamble(&roots, &overrides, &state.server_root.join("lib")) {
        Ok(s) => s,
        Err(e) => return Json(JqResponse { results: None, error: Some(e) }),
    };

    let combined = format!("{}{}", preamble, req.filter);
    let loader  = PreludeLoader();
    let context = std::iter::once(Ok::<XqValue, xq::InputError>(XqValue::Null));
    let input   = std::iter::empty::<Result<XqValue, xq::InputError>>();

    match run_query(&combined, context, input, &loader) {
        Err(e) => Json(JqResponse { results: None, error: Some(e.to_string()) }),
        Ok(iter) => {
            let mut results = Vec::new();
            let mut err_msg = None;
            for item in iter {
                match item {
                    Err(e) => { err_msg = Some(e.to_string()); break; }
                    Ok(v)  => match serde_json::to_value(&v) {
                        Err(e) => { err_msg = Some(e.to_string()); break; }
                        Ok(jv) => results.push(jv),
                    },
                }
            }
            match err_msg {
                Some(e) => Json(JqResponse { results: None, error: Some(e) }),
                None    => Json(JqResponse { results: Some(results), error: None }),
            }
        }
    }
}


// ── boxes: compile declared jq boxes into tables (doc/box_backend_design.md §5) ──

/// A box compiled from a loaded library, held in memory for this server.
#[derive(Clone, Serialize)]
struct CompiledBox {
    name: String,
    lib: String,
    /// The declaration line as written in the library's boxes section.
    decl: String,
    /// Compiled by composition (joining the callees' tables) rather than by
    /// enumerating the expanded matrix.
    composed: bool,
    params: Vec<String>,
    expose: Vec<String>,
    vars: Vec<String>,
    rows: usize,
    uncovered_paths: usize,
    formula: String,
    /// Projected internals of the definition (renamed per call site on expansion).
    internals: Vec<String>,
    /// Rows of the negative table (models of ¬box over the same columns).
    rows_neg: usize,
    /// Both tables are proven minimum covers (exact Quine–McCluskey).
    exact_min: bool,
    /// Per table: proven minimum, and milliseconds spent minimizing.
    exact_min_pos: bool,
    exact_min_neg: bool,
    minimize_ms_pos: u64,
    minimize_ms_neg: u64,
    /// Effective minimization budget (declaration override or default).
    budget_cubes: usize,
    budget_ms: u64,
    /// Milliseconds spent minimizing both tables.
    minimize_ms: u64,
    #[serde(skip)]
    table: Table,
    /// The negative table — compiled from the definition's own NNF when nothing
    /// is projected, else the complement of `table` (¬∃U.B = ∀U.¬B).
    #[serde(skip)]
    table_neg: Option<Table>,
}

#[derive(Deserialize)]
struct BoxesCompileRequest {
    /// Only these libraries (paths); default: every loaded library.
    #[serde(default)] libs: Vec<String>,
    #[serde(default = "BoxesCompileRequest::default_max")] max_uncovered_paths: usize,
    #[serde(default = "BoxesCompileRequest::default_timeout")] timeout_secs: u64,
    /// Also write `<server_root>/boxes/<name>.json` (the `sat --boxes` table format).
    #[serde(default)] save: bool,
}
impl BoxesCompileRequest {
    fn default_max() -> usize { 1_000_000 }
    fn default_timeout() -> u64 { 120 }
}

/// A library whose boxes have been compiled: the key of the source they were
/// compiled from ([`lib_key`]) and the per-declaration statuses.
#[derive(Clone)]
struct CompiledLib { key: u64, statuses: Vec<serde_json::Value> }

/// A library's source: the loaded copy if it is loaded, else `lib/<path>` on
/// disk — a dependency that is not loaded, whose jq definitions the preamble
/// pulls in the same way (`resolve_preamble`).
fn lib_source(state: &AppState, path: &str) -> Result<JqLibEntry, String> {
    if let Some(l) = state.jq_libs.lock().unwrap().iter().find(|l| l.path == path) { return Ok(l.clone()); }
    if path.is_empty() || path.contains('/') || path.contains('\\') || path.contains("..") {
        return Err(format!("invalid dependency path: {path}"));
    }
    let raw = std::fs::read_to_string(state.server_root.join("lib").join(path))
        .map_err(|e| format!("reading dependency {path}: {e}"))?;
    lib_entry_from_raw(path, &raw)
}

/// What a library's compiled boxes depend on: its deps list, its jq content,
/// its box declarations, and the keys of its dependencies' compiled boxes
/// (so a change deep in a dependency recompiles every dependant).
fn lib_key(entry: &JqLibEntry, dep_keys: &HashMap<String, u64>) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    entry.deps.hash(&mut h);
    entry.content.hash(&mut h);
    entry.boxes.hash(&mut h);
    for d in &entry.deps { dep_keys.get(d).copied().unwrap_or(0).hash(&mut h); }
    h.finish()
}

/// Bring the boxes of `roots` and of every library they (transitively)
/// depend on up to date, in dependency order — a definition may call boxes
/// of a dependency, and a dependency's boxes are available whether or not it
/// is loaded, exactly like its jq definitions.  A library is (re)compiled when
/// it is listed in `force` or its [`lib_key`] differs from the one its boxes
/// were compiled from; the rest are left alone.  First, the boxes of every
/// library that no loaded library depends on any more are dropped
/// ([`prune_unreachable_boxes`]) — a dependency's boxes come and go with its
/// dependants, and a definition must not compile against a table that is
/// about to disappear.  Returns the statuses of the libraries compiled in
/// this pass, in that order, each tagged with `lib`.
async fn ensure_boxes_compiled(state: &AppState, roots: &[String], force: &[String], max_paths: usize, timeout_secs: u64) -> Vec<serde_json::Value> {
    prune_unreachable_boxes(state);
    compile_stale_boxes(state, roots, force, max_paths, timeout_secs).await
}

/// Drop the compiled boxes (and the compile record) of every library outside
/// the loaded libraries' dependency closure — a dependency that was pulled in
/// for a library since unloaded, or removed from a library's deps.  Left alone
/// when the closure cannot be resolved (a cycle, a missing file): nothing is
/// dropped on an error.  Returns the paths pruned.
fn prune_unreachable_boxes(state: &AppState) -> Vec<String> {
    let deps_of = |path: &str| lib_source(state, path).map(|l| l.deps);
    let Ok(reachable) = resolve_lib_order(&loaded_paths(state), &deps_of) else { return Vec::new() };
    let mut compiled = state.compiled_libs.lock().unwrap();
    let mut pruned: Vec<String> = compiled.keys().filter(|p| !reachable.contains(p)).cloned().collect();
    pruned.sort();
    for p in &pruned { compiled.remove(p); }
    state.compiled_boxes.lock().unwrap().retain(|b| reachable.contains(&b.lib));
    pruned
}

/// The compile part of [`ensure_boxes_compiled`].
async fn compile_stale_boxes(state: &AppState, roots: &[String], force: &[String], max_paths: usize, timeout_secs: u64) -> Vec<serde_json::Value> {
    // Read every library once (the order resolver asks for deps; the loop
    // below for the rest) — finished before the first await so the handler
    // futures stay `Send`.
    let (order, sources) = {
        let sources: std::cell::RefCell<HashMap<String, Result<JqLibEntry, String>>> = std::cell::RefCell::new(HashMap::new());
        let source = |path: &str| -> Result<JqLibEntry, String> {
            sources.borrow_mut().entry(path.to_string()).or_insert_with(|| lib_source(state, path)).clone()
        };
        let order = resolve_lib_order(roots, &|path| source(path).map(|l| l.deps));
        (order, sources.into_inner())
    };
    let order = match order {
        Ok(o) => o,
        Err(e) => return vec![serde_json::json!({ "error": e })],
    };
    let (mut keys, mut out) = (HashMap::<String, u64>::new(), Vec::new());
    for path in &order {
        let entry = match sources.get(path).cloned().unwrap_or_else(|| lib_source(state, path)) {
            Ok(e) => e,
            Err(e) => { out.push(serde_json::json!({ "lib": path, "error": e })); continue; }
        };
        let key = lib_key(&entry, &keys);
        let current = state.compiled_libs.lock().unwrap().get(path).map(|c| c.key);
        if force.contains(path) || current != Some(key) {
            let statuses = compile_lib_boxes(state, &entry, max_paths, timeout_secs).await;
            state.compiled_libs.lock().unwrap().insert(path.clone(), CompiledLib { key, statuses: statuses.clone() });
            out.extend(statuses.into_iter().map(|mut st| { st["lib"] = serde_json::json!(path); st }));
        }
        keys.insert(path.clone(), key);
    }
    out
}

/// The loaded libraries' paths, in load order.
fn loaded_paths(state: &AppState) -> Vec<String> {
    state.jq_libs.lock().unwrap().iter().map(|l| l.path.clone()).collect()
}

/// Forget a library: its loaded copy, its compiled boxes and their record.
/// (A following [`ensure_boxes_compiled`] pulls it back in from disk if a
/// loaded library still depends on it, and drops the boxes of dependencies
/// only it needed.)
fn unload_lib(state: &AppState, path: &str) {
    state.jq_libs.lock().unwrap().retain(|e| e.path != path);
    state.compiled_boxes.lock().unwrap().retain(|b| b.lib != path);
    state.compiled_libs.lock().unwrap().remove(path);
}

/// Compile (or recompile) the boxes declared by one library (loaded, or a
/// dependency read from disk), replacing that library's entries in the store
/// — so a declaration that was removed or now fails disappears.  A definition
/// may call the boxes of the library's dependency closure (compiled first:
/// [`ensure_boxes_compiled`]) and those declared earlier in its own block —
/// not the boxes of an unrelated loaded library: only declared deps trigger
/// recompilation.  Returns one status per declaration.
async fn compile_lib_boxes(state: &AppState, lib: &JqLibEntry, max_paths: usize, timeout_secs: u64) -> Vec<serde_json::Value> {
    if lib.boxes.is_empty() {
        state.compiled_boxes.lock().unwrap().retain(|b| b.lib != lib.path);
        return Vec::new();
    }
    // This library and its transitive deps (empty only if unresolvable —
    // then every compiled box is visible, as a fallback).
    let closure: Vec<String> = resolve_lib_order(std::slice::from_ref(&lib.path), &|p| lib_source(state, p).map(|l| l.deps)).unwrap_or_default();
    // The jq preamble: every loaded library plus this one (and their deps).
    let libs = state.jq_libs.lock().unwrap().clone();
    let mut roots: Vec<String> = libs.iter().map(|l| l.path.clone()).collect();
    if !roots.contains(&lib.path) { roots.push(lib.path.clone()); }
    let mut overrides = HashMap::new();
    for l in &libs { overrides.insert(l.path.clone(), (l.deps.clone(), l.content.clone())); }
    overrides.insert(lib.path.clone(), (lib.deps.clone(), lib.content.clone()));
    let preamble = match resolve_preamble(&roots, &overrides, &state.server_root.join("lib")) {
        Ok(p) => p,
        Err(e) => return vec![serde_json::json!({ "error": e })],
    };
    let (mut statuses, mut compiled_now) = (Vec::new(), Vec::new());
    for line in &lib.boxes {
        let d = match parse_box_decl(line) {
            Ok(d) => d,
            Err(e) => { statuses.push(serde_json::json!({ "decl": line, "name": line.split('(').next().unwrap_or("").trim(), "error": e })); continue; }
        };
        let formula = match box_formula(&preamble, &d, None) {
            Ok(f) => f,
            Err(e) => { statuses.push(serde_json::json!({ "name": d.name, "error": e })); continue; }
        };
        let neg_formula = match box_negation_formula(&preamble, &d) {
            Ok(f) => f,
            Err(e) => { statuses.push(serde_json::json!({ "name": d.name, "error": format!("negation: {e}") })); continue; }
        };
        let budget = MinimizeBudget::new(d.budget.cubes, d.budget.ms);
        // A definition may call boxes declared earlier (in this library or a
        // loaded one).  A conjunction of calls is compiled by composition —
        // joining the callees' tables, hidden variables projected as the
        // join proceeds — which never touches the expanded matrix; anything
        // else expands the calls and enumerates paths.
        let (formula, composed): (String, Option<Table>) = {
            // This library's previous tables are stale (being replaced): only
            // the declarations compiled so far in this pass count for it.
            let store = state.compiled_boxes.lock().unwrap().clone();
            let visible = |b: &&CompiledBox| b.lib != lib.path && (closure.is_empty() || closure.contains(&b.lib));
            let find = |name: &str| compiled_now.iter().chain(store.iter().filter(visible)).find(|b: &&CompiledBox| b.name == name);
            let lookup = |name: &str| find(name).map(|b| BoxSig { params: b.table.params.clone(), internals: b.internals.clone(), formula: b.formula.clone() });
            let lookup_t = |name: &str| find(name).map(|b| (BoxSig { params: b.table.params.clone(), internals: b.internals.clone(), formula: b.formula.clone() }, b.table.clone()));
            let hint = |name: &str| {
                if lib.boxes.iter().any(|l| parse_box_decl(l).is_ok_and(|b| b.name == name)) {
                    Some(format!("declared later in {} — a definition may only call boxes declared before it", lib.path))
                } else if let Some((other, _)) = declaring_compiled_lib(state, name) && !closure.contains(&other) {
                    Some(format!("declared in {other}, which is not a dependency of {} — list it in the deps block", lib.path))
                } else { unknown_box_hint(state, name) }
            };
            let composed = compile_box_by_join(&d.name, &formula, &d.params, &d.expose, &lookup_t, &budget).ok();
            match expand_box_calls_with(&formula, &lookup, &hint) {
                Ok(f) => (f, composed),
                Err(e) => { statuses.push(serde_json::json!({ "name": d.name, "error": format!("definition: {e}") })); continue; }
            }
        };
        let dur = std::time::Duration::from_secs(timeout_secs);
        let is_composed = composed.is_some();
        let result: Result<Table, String> = match composed {
            Some(t) => Ok(t),
            None => match tokio::time::timeout(dur, compile_box(&d.name, &formula, &d.params, &d.expose, max_paths, &budget)).await {
                Err(_) => Err(format!("compile timed out after {timeout_secs} s")),
                Ok(r) => r,
            },
        };
        match result {
            Err(e) => statuses.push(serde_json::json!({ "name": d.name, "error": e })),
            Ok(table) => {
                // The negative table (§2.2: two tables per box): from the
                // declaration's `negation` clause when it has one (compiled like a
                // positive table, over the same interface), else exact from the
                // definition's own NNF when nothing is projected (and the box was
                // not composed — its expansion may be enormous), else the complement.
                let table_neg: Option<Table> = if let Some(nf) = &neg_formula {
                    match tokio::time::timeout(dur, compile_box(&format!("{}'", d.name), nf, &d.params, &d.expose, max_paths, &budget)).await {
                        Ok(Ok(t)) if t.vars == table.vars => Some(t),
                        Ok(Ok(t)) => { statuses.push(serde_json::json!({ "name": d.name, "error": format!("negation: its variables {:?} differ from the definition's {:?}", t.vars, table.vars) })); continue; }
                        Ok(Err(e)) => { statuses.push(serde_json::json!({ "name": d.name, "error": format!("negation: {e}") })); continue; }
                        Err(_) => { statuses.push(serde_json::json!({ "name": d.name, "error": format!("negation: compile timed out after {timeout_secs} s") })); continue; }
                    }
                } else if table.internals_projected.is_empty() && !is_composed {
                    match tokio::time::timeout(dur, compile_box_polarity(&d.name, &formula, &d.params, &d.expose, max_paths, true, &budget)).await {
                        Ok(Ok(t)) => Some(t),
                        Ok(Err(e)) => { eprintln!("{}: negative table from the definition failed ({e}); using the complement", d.name); table.complement(20, &budget).ok() }
                        Err(_) => { eprintln!("{}: negative table from the definition timed out after {timeout_secs} s; using the complement", d.name); table.complement(20, &budget).ok() }
                    }
                } else { table.complement(20, &budget).ok() };
                let rows_neg = table_neg.as_ref().map_or(0, |t| t.rows.len());
                let exact_min = table.exact_min && table_neg.as_ref().is_none_or(|t| t.exact_min);
                let (exact_min_pos, exact_min_neg) = (table.exact_min, table_neg.as_ref().is_none_or(|t| t.exact_min));
                let (minimize_ms_pos, minimize_ms_neg) = (table.minimize_ms, table_neg.as_ref().map_or(0, |t| t.minimize_ms));
                let minimize_ms = minimize_ms_pos + minimize_ms_neg;
                statuses.push(serde_json::json!({
                    "name": d.name, "params": table.params, "vars": table.vars, "rows": table.rows.len(), "rows_neg": rows_neg,
                    "exact_min": exact_min, "minimize_ms": minimize_ms, "budget_cubes": budget.max_cubes, "budget_ms": budget.time.as_millis() as u64,
                    "exact_min_pos": exact_min_pos, "exact_min_neg": exact_min_neg, "minimize_ms_pos": minimize_ms_pos, "minimize_ms_neg": minimize_ms_neg,
                    "composed": is_composed,
                    "uncovered_paths": table.uncovered_paths, "formula": table.formula,
                }));
                compiled_now.push(CompiledBox {
                    name: d.name.clone(), lib: lib.path.clone(), decl: line.trim().to_string(), composed: is_composed, params: d.params.clone(), expose: d.expose.clone(),
                    vars: table.vars.clone(), rows: table.rows.len(), uncovered_paths: table.uncovered_paths,
                    formula: table.formula.clone(), internals: table.internals_projected.clone(), rows_neg, exact_min,
                    exact_min_pos, exact_min_neg, minimize_ms_pos, minimize_ms_neg,
                    budget_cubes: budget.max_cubes, budget_ms: budget.time.as_millis() as u64, minimize_ms, table, table_neg,
                });
            }
        }
    }
    let mut store = state.compiled_boxes.lock().unwrap();
    store.retain(|b| b.lib != lib.path);
    store.extend(compiled_now);
    statuses
}

/// Recompile the boxes of the loaded libraries (all, or `libs`).  Boxes are
/// compiled automatically on library load and save; this is the manual /
/// scripted entry point, and the one that can `save` the tables to disk.
async fn boxes_compile_handler(
    State(state): State<AppState>,
    Json(req): Json<BoxesCompileRequest>,
) -> Json<serde_json::Value> {
    let paths: Vec<String> = loaded_paths(&state).into_iter().filter(|p| req.libs.is_empty() || req.libs.contains(p)).collect();
    let (mut compiled, mut errors) = (Vec::new(), Vec::new());
    for st in ensure_boxes_compiled(&state, &paths, &paths, req.max_uncovered_paths, req.timeout_secs).await {
        let lib = st["lib"].as_str().unwrap_or("").to_string();
        if let Some(e) = st.get("error").and_then(|e| e.as_str()) { errors.push(format!("{lib}: {e}")); } else { compiled.push(st); }
    }
    if req.save {
        let dir = state.server_root.join("boxes");
        let _ = std::fs::create_dir_all(&dir);
        let store = state.compiled_boxes.lock().unwrap();
        for b in store.iter().filter(|b| paths.contains(&b.lib)) {
            if let Err(e) = std::fs::write(dir.join(format!("{}.json", b.name)), serde_json::to_string_pretty(&b.table.to_json()).unwrap()) {
                errors.push(format!("{}: save: {}", b.name, e));
            }
        }
    }
    Json(serde_json::json!({ "compiled": compiled, "errors": errors }))
}

/// The compiled boxes, plus the declarations that failed to compile
/// (`failed: [{name, lib, error}]`) so a client can tell "not a box" from
/// "a box that did not compile".
async fn boxes_list_handler(State(state): State<AppState>) -> Json<serde_json::Value> {
    let boxes = state.compiled_boxes.lock().unwrap().clone();
    let compiled = state.compiled_libs.lock().unwrap().clone();
    let mut failed: Vec<serde_json::Value> = Vec::new();
    for (lib, c) in &compiled {
        for st in &c.statuses {
            if let Some(e) = st["error"].as_str() {
                failed.push(serde_json::json!({ "name": st["name"], "lib": lib, "error": e }));
            }
        }
    }
    failed.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
    Json(serde_json::json!({ "boxes": boxes, "failed": failed }))
}

async fn boxes_table_handler(
    State(state): State<AppState>,
    Query(q): Query<HashMap<String, String>>,
) -> Json<serde_json::Value> {
    let name = q.get("name").cloned().unwrap_or_default();
    let store = state.compiled_boxes.lock().unwrap();
    match store.iter().find(|b| b.name == name) {
        Some(b) => Json(b.table.to_json()),
        None => Json(serde_json::json!({ "error": format!("no compiled box named {name}") })),
    }
}

async fn boxes_delete_handler(
    State(state): State<AppState>,
    Query(q): Query<HashMap<String, String>>,
) -> Json<serde_json::Value> {
    let name = q.get("name").cloned().unwrap_or_default();
    let mut store = state.compiled_boxes.lock().unwrap();
    let before = store.len();
    let libs: Vec<String> = store.iter().filter(|b| b.name == name).map(|b| b.lib.clone()).collect();
    store.retain(|b| b.name != name);
    // The library's boxes are no longer complete: the next load/save/compile recompiles it.
    let mut compiled = state.compiled_libs.lock().unwrap();
    for lib in libs { compiled.remove(&lib); }
    Json(serde_json::json!({ "ok": true, "removed": before - store.len() }))
}

// ── jq-lib handlers ───────────────────────────────────────────────────────────

#[derive(Deserialize)]
struct JqLibRequest {
    path: String,
}

async fn jq_lib_list_handler(State(state): State<AppState>) -> Json<serde_json::Value> {
    let libs = state.jq_libs.lock().unwrap().clone();
    Json(serde_json::json!({ "libs": libs }))
}

async fn jq_lib_files_handler(State(state): State<AppState>) -> Json<serde_json::Value> {
    let lib_dir = state.server_root.join("lib");
    match std::fs::read_dir(&lib_dir) {
        Err(_) => Json(serde_json::json!({ "files": [] })),
        Ok(entries) => {
            let mut files: Vec<String> = entries
                .filter_map(|e| e.ok())
                .filter(|e| e.path().extension().and_then(|x| x.to_str()) == Some("jq"))
                .filter_map(|e| e.file_name().into_string().ok())
                .collect();
            files.sort();
            Json(serde_json::json!({ "files": files }))
        }
    }
}

/// Build a library entry from a `.jq` file's raw text: split off deps, tests
/// and the box declarations.
fn lib_entry_from_raw(path: &str, raw: &str) -> Result<JqLibEntry, String> {
    let (deps, content_raw, tests) = split_file(raw);
    let (content, boxes) = split_boxes(&content_raw);
    let name = std::path::Path::new(path).file_stem().and_then(|s| s.to_str())
        .ok_or_else(|| "invalid file path".to_string())?.to_string();
    Ok(JqLibEntry { path: path.to_string(), name, deps, content, tests, boxes })
}

async fn jq_lib_load_handler(
    State(state): State<AppState>,
    Json(req): Json<JqLibRequest>,
) -> Json<serde_json::Value> {
    let full_path = state.server_root.join("lib").join(&req.path);
    let raw = match std::fs::read_to_string(&full_path) {
        Ok(c)  => c,
        Err(e) => return Json(serde_json::json!({ "error": e.to_string() })),
    };
    let entry = match lib_entry_from_raw(&req.path, &raw) {
        Ok(e)  => e,
        Err(e) => return Json(serde_json::json!({ "error": e })),
    };
    {
        let mut libs = state.jq_libs.lock().unwrap();
        if let Some(pos) = libs.iter().position(|e| e.path == req.path) { libs[pos] = entry; } else { libs.push(entry); }
    }
    // Boxes follow the libraries: compile what changed — this library's
    // declarations, first its dependencies' if they are new, then those of
    // any loaded library that depends on it.
    let boxes = ensure_boxes_compiled(&state, &loaded_paths(&state), &[], BoxesCompileRequest::default_max(), BoxesCompileRequest::default_timeout()).await;
    Json(serde_json::json!({ "ok": true, "boxes": boxes }))
}

async fn jq_lib_unload_handler(
    State(state): State<AppState>,
    Json(req): Json<JqLibRequest>,
) -> Json<serde_json::Value> {
    unload_lib(&state, &req.path);
    // A loaded library may still depend on it: then its boxes come back from disk.
    let boxes = ensure_boxes_compiled(&state, &loaded_paths(&state), &[], BoxesCompileRequest::default_max(), BoxesCompileRequest::default_timeout()).await;
    Json(serde_json::json!({ "ok": true, "boxes": boxes }))
}

/// Delete a `.jq` file from `lib/` on disk.  Refuses if any other `.jq` file
/// in `lib/` lists the target as a dep — the dependants must be fixed or
/// deleted first.  On success also unloads the file from the in-memory libs.
async fn jq_lib_delete_handler(
    State(state): State<AppState>,
    Json(req): Json<JqLibRequest>,
) -> Json<serde_json::Value> {
    if req.path.is_empty() || req.path.contains('/') || req.path.contains('\\') || req.path.contains("..") {
        return Json(serde_json::json!({ "error": "invalid path" }));
    }
    let lib_dir = state.server_root.join("lib");
    let full_path = lib_dir.join(&req.path);
    if !full_path.exists() {
        return Json(serde_json::json!({ "error": format!("{} does not exist", req.path) }));
    }

    // Scan every other .jq file in lib/ and see whose deps list names this one.
    let mut dependants: Vec<String> = Vec::new();
    match std::fs::read_dir(&lib_dir) {
        Err(e) => return Json(serde_json::json!({ "error": format!("listing lib/: {}", e) })),
        Ok(entries) => {
            for entry in entries.filter_map(|e| e.ok()) {
                let p = entry.path();
                if p.extension().and_then(|x| x.to_str()) != Some("jq") { continue; }
                let Some(name) = p.file_name().and_then(|s| s.to_str()) else { continue; };
                if name == req.path { continue; } // skip self
                if let Ok(raw) = std::fs::read_to_string(&p) {
                    let (deps, _c, _t) = split_file(&raw);
                    if deps.iter().any(|d| d == &req.path) {
                        dependants.push(name.to_string());
                    }
                }
            }
        }
    }
    if !dependants.is_empty() {
        dependants.sort();
        return Json(serde_json::json!({
            "error": format!(
                "cannot delete {}: still referenced by {}",
                req.path,
                dependants.join(", "),
            ),
            "dependants": dependants,
        }));
    }

    if let Err(e) = std::fs::remove_file(&full_path) {
        return Json(serde_json::json!({ "error": e.to_string() }));
    }
    // Drop from in-memory loaded libs (and the compiled boxes) if present.
    unload_lib(&state, &req.path);
    Json(serde_json::json!({ "ok": true }))
}

#[derive(Deserialize)]
struct JqLibSaveRequest {
    path:    String,
    #[serde(default)]
    deps:    Vec<String>,
    content: String,
    #[serde(default)]
    tests:   String,
    #[serde(default)]
    boxes:   Vec<String>,
}

/// Write a library's deps / content / tests back to `lib/{path}` on disk and
/// refresh the in-memory copy so subsequent `/jq` requests see the change.
async fn jq_lib_save_handler(
    State(state): State<AppState>,
    Json(req): Json<JqLibSaveRequest>,
) -> Json<serde_json::Value> {
    // Reject anything that would escape the lib/ directory.  `PathBuf::file_name`
    // exists for exactly this reason but we need the raw component — disallow
    // separators and parent references explicitly.
    if req.path.contains('/') || req.path.contains('\\') || req.path.contains("..") {
        return Json(serde_json::json!({ "error": "invalid path" }));
    }
    // Validate each dep the same way.
    for d in &req.deps {
        if d.is_empty() || d.contains('/') || d.contains('\\') || d.contains("..") {
            return Json(serde_json::json!({ "error": format!("invalid dependency path: {}", d) }));
        }
        if d == &req.path {
            return Json(serde_json::json!({ "error": "a library cannot depend on itself" }));
        }
    }
    // Validate the box declarations before anything touches the disk.
    let boxes: Vec<String> = req.boxes.iter().map(|b| b.trim().to_string()).filter(|b| !b.is_empty()).collect();
    for b in &boxes {
        if let Err(e) = parse_box_decl(b) {
            return Json(serde_json::json!({ "error": format!("box declaration {b:?}: {e}") }));
        }
    }
    let full_path = state.server_root.join("lib").join(&req.path);
    let on_disk = join_file(&req.deps, &join_boxes(&req.content, &boxes), &req.tests);
    if let Err(e) = std::fs::write(&full_path, &on_disk) {
        return Json(serde_json::json!({ "error": e.to_string() }));
    }
    // Update any loaded in-memory copy, then recompile its boxes.
    let loaded = {
        let mut libs = state.jq_libs.lock().unwrap();
        match libs.iter_mut().find(|e| e.path == req.path) {
            Some(entry) => { entry.deps = req.deps; entry.content = req.content; entry.tests = req.tests; entry.boxes = boxes; true }
            None => false,
        }
    };
    // Recompile its boxes and those of every loaded library that depends on
    // it (a dependency read from disk is refreshed by the same rule).
    let statuses = if loaded || state.compiled_libs.lock().unwrap().contains_key(&req.path) {
        ensure_boxes_compiled(&state, &loaded_paths(&state), &[], BoxesCompileRequest::default_max(), BoxesCompileRequest::default_timeout()).await
    } else { Vec::new() };
    Json(serde_json::json!({ "ok": true, "boxes": statuses }))
}

// ── Examples handlers ─────────────────────────────────────────────────────────

const EXAMPLES_FILE: &str = "examples.json";

#[derive(Serialize, Deserialize, Clone)]
struct Example {
    label: String,
    f:     String,
}

async fn load_examples_handler() -> Json<serde_json::Value> {
    match std::fs::read_to_string(EXAMPLES_FILE) {
        Err(_)      => Json(serde_json::json!({ "examples": null })),
        Ok(content) => match serde_json::from_str::<Vec<Example>>(&content) {
            Err(e)   => Json(serde_json::json!({ "error": e.to_string() })),
            Ok(list) => Json(serde_json::json!({ "examples": list })),
        },
    }
}

async fn save_examples_handler(Json(list): Json<Vec<Example>>) -> Json<serde_json::Value> {
    match serde_json::to_string_pretty(&list) {
        Err(e)      => Json(serde_json::json!({ "error": e.to_string() })),
        Ok(content) => match std::fs::write(EXAMPLES_FILE, content) {
            Err(e)  => Json(serde_json::json!({ "error": e.to_string() })),
            Ok(_)   => Json(serde_json::json!({ "ok": true })),
        },
    }
}

// ── Logic handlers ────────────────────────────────────────────────────────────

#[derive(Deserialize)]
struct ExportRequest {
    formula: String,
    dir: String,
}

/// Write a box formula as files for the CLI: `residual.cnf` (Tseitin of
/// the formula with its box calls atomized, satisfiability form),
/// `boxes.json` (each call's two implication tables as rows over DIMACS
/// variables, the direct form `sat --boxes` reads), and `expanded.cnf`
/// (Tseitin of the formula with every call expanded -- the plain CNF).
async fn boxes_export_handler(State(state): State<AppState>, Json(req): Json<ExportRequest>) -> Json<serde_json::Value> {
    match boxes_export(&state, &req.formula, std::path::Path::new(&req.dir)) {
        Ok(v) => Json(v),
        Err(e) => Json(serde_json::json!({ "error": e })),
    }
}

fn write_dimacs(path: &std::path::Path, nvars: i32, clauses: &[Vec<i32>]) -> Result<(), String> {
    let mut s = String::with_capacity(clauses.len() * 16 + 32);
    s.push_str(&format!("p cnf {} {}\n", nvars, clauses.len()));
    for c in clauses { for l in c { s.push_str(&l.to_string()); s.push(' '); } s.push_str("0\n"); }
    std::fs::write(path, s).map_err(|e| format!("{}: {e}", path.display()))
}

fn boxes_export(state: &AppState, formula: &str, dir: &std::path::Path) -> Result<serde_json::Value, String> {
    use and_i_try::cadical::tseitin_encode;
    use and_i_try::boxes::compile::implication_box;
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let (text, ctx) = build_box_context(state, formula)?;
    let mut m = Matrix::try_from(text.as_str())?;
    let (tables, names, _) = build_box_tables(&ctx, &mut m)?;
    let mut next = names.len() as i32 + 1;
    let (root, mut clauses) = tseitin_encode(&m.nnf, &mut next);
    clauses.push(vec![root]);
    write_dimacs(&dir.join("residual.cnf"), next - 1, &clauses)?;
    let mut insts = Vec::new();
    let (mut nrows, mut nb) = (0usize, 0usize);
    for c in &tables.calls {
        for b in [implication_box(c.pos.rows.clone(), c.atom, true), implication_box(c.neg.rows.clone(), c.atom, false)] {
            let rows: Vec<Vec<i32>> = b.rows.iter()
                .map(|r| r.iter().map(|l| if l.neg { -(l.var as i32 + 1) } else { l.var as i32 + 1 }).collect()).collect();
            nrows += rows.len(); nb += 1;
            insts.push(serde_json::json!({ "rows": rows }));
        }
    }
    std::fs::write(dir.join("boxes.json"), serde_json::to_string(&insts).unwrap()).map_err(|e| e.to_string())?;
    let expanded = expand_formula(state, formula)?;
    let me = Matrix::try_from(expanded.as_str())?;
    let mut next_e = me.ast.vars.len() as i32 + 1;
    let (root_e, mut clauses_e) = tseitin_encode(&me.nnf, &mut next_e);
    clauses_e.push(vec![root_e]);
    write_dimacs(&dir.join("expanded.cnf"), next_e - 1, &clauses_e)?;
    Ok(serde_json::json!({ "calls": tables.calls.len(), "boxes": nb, "rows": nrows,
                            "residual_vars": next - 1, "residual_clauses": clauses.len(),
                            "expanded_vars": next_e - 1, "expanded_clauses": clauses_e.len() }))
}

#[derive(Deserialize)]
struct FormulaRequest {
    formula: String,
    #[serde(default)]
    no_cover: bool,
    /// Backend selector — one of "boxes", "smart", "cdcl", "eff",
    /// "greedy_cdcl", "greedy_eff".  Defaults to `boxes` (matches the UI
    /// selector's initial value); `boxes` falls back to `greedy_eff` when the
    /// formula has no box calls.
    #[serde(default = "default_backend")]
    backend: String,
    /// With the `boxes` backend: keep box calls as units (collapsed matrix +
    /// compiled tables).  Off, the boxes backend runs `greedy_eff` on the
    /// expanded formula like any other backend.
    #[serde(default = "default_true")]
    box_aware: bool,
}

fn default_true() -> bool { true }

fn default_backend() -> String { "boxes".to_string() }

/// Internal enum form of the request's `backend` string.  Constructed
/// in the handler via `parse_backend(&req.backend)`; on unknown
/// strings we fall back to `GreedyEff` rather than erroring (the UI
/// only sends a value from its known list, but a stale client could
/// send anything).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Backend {
    /// Row engine over compiled box tables (`and_i_try::boxes::Engine`): box
    /// calls stay atoms, the residual is Tseitin-encoded, each atom is tied
    /// to its box by `atom ⇒ table` / `¬atom ⇒ ¬table` rows.
    Boxes,
    /// Single-DFS `BacktrackWhenCoveredController`.  Used by the
    /// `paths` view (it needs the full cover certificates).  Not
    /// exposed in the UI selector.
    Backtrack,
    /// Single-DFS `SmartController`.  Previous default for valid /
    /// satisfiable.
    Smart,
    /// Single-DFS `CdclController`.
    Cdcl,
    /// Single-DFS `EffectiveCountWrapper<CdclController>` — CDCL with
    /// the effective-path-count layer wrapped around it, no dual
    /// framework overhead.
    Eff,
    /// Dual `GreedyMaxCoverController × CdclDualPathController`.
    GreedyCdcl,
    /// Dual `GreedyMaxCoverController × EffectivePathController`.
    /// New default for valid / satisfiable; currently the strongest
    /// matrix-method configuration on most rows of the focused
    /// 27-bit bench.
    GreedyEff,
}

// (`Backend::is_dual` helper omitted — the match arm in
// `start_classify_job` directly handles the dual variants.)

fn parse_backend(s: &str) -> Backend {
    match s {
        "boxes"       => Backend::Boxes,
        "smart"       => Backend::Smart,
        "cdcl"        => Backend::Cdcl,
        "eff"         => Backend::Eff,
        "greedy_cdcl" => Backend::GreedyCdcl,
        "greedy_eff"  => Backend::GreedyEff,
        _             => Backend::GreedyEff,
    }
}

#[derive(Deserialize)]
struct SimplifyRequest {
    formula: String,
    #[serde(default)]
    cnf: bool,
}

#[derive(Deserialize)]
struct PathsRequest {
    formula: String,
    #[serde(default = "default_paths_class_limit")]
    paths_class_limit: usize,
    #[serde(default)]
    complement: bool,
    /// Keep box calls as units: paths of the collapsed matrix, each checked
    /// against the box tables.
    #[serde(default)]
    box_aware: bool,
}

fn default_paths_class_limit() -> usize { 100 }

#[derive(Serialize)]
struct SimplifyResponse {
    result: Option<String>,
    error:  Option<String>,
}

/// Shared status response for valid, satisfiable, and paths jobs.
#[derive(Serialize)]
struct ClassifyStatusResponse {
    uncovered_paths:            Vec<String>,
    uncovered_path_positions:   Vec<Vec<Vec<usize>>>,
    cover_groups:               Vec<CoverGroup>,
    total_prefix_count:         usize,
    classified_count:           f64,
    total_path_count:           f64,
    elapsed_secs:               f64,
    hit_limit:                  bool,
    running:                    bool,
    is_complement:              bool,
    error:                      Option<String>,
    preprocessed_to:            Option<String>,
    solved_by:                  Option<String>,
}

fn classify_status(job: &ClassifyJob) -> ClassifyStatusResponse {
    // The drainer task keeps `snapshot.classified_count` updated for cover-
    // mode jobs (it adds the right-side cover count of every covered prefix).
    // For no_cover jobs the channel never sees Covered events so the snapshot
    // stays at zero until the run completes.  The worker meanwhile publishes
    // a live `path_count` (covered + uncovered detections) into the cancel
    // handle every few thousand traversal steps; surface that as a fallback
    // so the UI sees the count tick up in real time.
    let live = job.cancel.as_ref().map(|c| c.paths_so_far()).unwrap_or(0.0);
    let classified = job.snapshot.classified_count.max(live);
    ClassifyStatusResponse {
        uncovered_paths:          job.snapshot.uncovered_paths.clone(),
        uncovered_path_positions: job.snapshot.uncovered_path_positions.clone(),
        cover_groups:             job.snapshot.cover_groups.clone(),
        total_prefix_count:       job.snapshot.total_prefix_count,
        classified_count:         classified,
        total_path_count:         job.total_path_count,
        elapsed_secs:             job.finished_secs.unwrap_or_else(|| job.start_time.map_or(0.0, |t| t.elapsed().as_secs_f64())),
        hit_limit:                job.snapshot.hit_limit,
        running:                  job.running,
        is_complement:            job.is_complement,
        error:                    job.error.clone(),
        preprocessed_to:          job.snapshot.preprocessed_to.clone(),
        solved_by:                job.solved_by.clone(),
    }
}

async fn simplify_handler(State(state): State<AppState>, Json(req): Json<SimplifyRequest>) -> Json<SimplifyResponse> {
    let formula = match expand_formula(&state, &req.formula) {
        Ok(f) => f,
        Err(e) => return Json(SimplifyResponse { result: None, error: Some(e) }),
    };
    let result = if req.cnf {
        and_i_try::simplify_cnf(&formula)
    } else {
        and_i_try::simplify_dnf(&formula)
    };
    match result {
        Ok(r)  => Json(SimplifyResponse { result: Some(r), error: None }),
        Err(e) => Json(SimplifyResponse { result: None,    error: Some(e) }),
    }
}

/// Start a classify job: parse formula, launch `classify_paths`, spawn drainer.
///
/// `use_smart_controller` picks the controller flavour:
/// - `false` → `BacktrackWhenCoveredController`, the cover-aware DFS used
///   by the `paths` view (it needs the full cover certificates).
/// - `true` → `SmartController`, which preprocesses the target NNF for
///   cross-clause unit propagation.  Used by the `valid` and `satisfiable`
///   views, which only need a yes/no answer plus a witness — propagation
///   gets there much faster on structured formulas (adders, encoders).
///
/// `preprocess` enables Phase 1 NNF preprocessing (top-level unit
/// propagation) — runs `matrix.preprocess_for_search(complement)` and
/// hands the simplified NNF to the search.  Cover-pair and
/// path-position outputs are translated back to original-formula
/// positions so the UI renders them on the original formula's
/// diagram.  Lemma covers derived during preprocessing are appended
/// to `cover_groups` after the search completes.
fn start_classify_job(
    job_state: Arc<Mutex<ClassifyJob>>,
    formula: &str,
    complement: bool,
    params: Option<and_i_try::matrix::PathParams>,
    backend: Backend,
    preprocess: bool,
    boxctx: Option<BoxContext>,
) -> Result<(), String> {
    use and_i_try::matrix::{
        Matrix, DynOnClass, PathsClass, NNF, Lit,
        default_classify_controller, format_lits, format_path,
    };
    use and_i_try::controller::{CdclController, SmartController};
    use and_i_try::preprocess::{PositionMap, ReconstructionStack};

    // Start the wall-clock timer here, before parsing and preprocessing,
    // so the UI's `elapsed_secs` reflects raw-input → verdict time and
    // is directly comparable with the cadical-style all-in numbers from
    // `bench_focused_top_config_preprocessed`.  Without this, the timer
    // would only cover the search phase and silently undercount the
    // user's wait by `pp` (3–7 ms on the focused benchmark formulas).
    let job_start = std::time::Instant::now();

    /// Simulate the matrix-method search's DFS through `ast`, counting
    /// leaf positions visited up to (and including) the moment when
    /// both `p1` and `p2` have been visited — i.e. the moment when
    /// `BacktrackWhenCoveredController` would detect the cover and
    /// back out.  The returned count matches the `prefix_length` the
    /// search would have reported for a search-found cover of this
    /// pair (within the variability introduced by alt-pick choices at
    /// unconstrained pick-one nodes — this simulation picks alt 0 at
    /// such nodes).
    ///
    /// `pick_one_is_sum` is `true` for satisfiability (search on
    /// complement: `Sum` is pick-one under De Morgan) and `false` for
    /// validity (search on `NNF`: `Prod` is pick-one).
    fn dfs_prefix_length_to_cover(
        ast: &NNF,
        p1: &[usize],
        p2: &[usize],
        pick_one_is_sum: bool,
    ) -> usize {
        fn is_strict_prefix(prefix: &[usize], full: &[usize]) -> bool {
            if prefix.len() >= full.len() { return false; }
            prefix.iter().zip(full.iter()).all(|(a, b)| a == b)
        }
        struct Ctx<'a> {
            p1: &'a [usize],
            p2: &'a [usize],
            pick_one_is_sum: bool,
            visited_p1: bool,
            visited_p2: bool,
            count: usize,
            done: bool,
        }
        fn walk(node: &NNF, pos: &mut Vec<usize>, ctx: &mut Ctx) {
            if ctx.done { return; }
            match node {
                NNF::Lit(_) => {
                    ctx.count += 1;
                    if pos.as_slice() == ctx.p1 { ctx.visited_p1 = true; }
                    if pos.as_slice() == ctx.p2 { ctx.visited_p2 = true; }
                    if ctx.visited_p1 && ctx.visited_p2 { ctx.done = true; }
                }
                NNF::Sum(ch) | NNF::Prod(ch) => {
                    let is_pick_one = match node {
                        NNF::Sum(_)  => ctx.pick_one_is_sum,
                        NNF::Prod(_) => !ctx.pick_one_is_sum,
                        NNF::Lit(_)  => unreachable!(),
                    };
                    if is_pick_one {
                        // At pick-one nodes, follow the constraint from
                        // p1 or p2 if pos is a strict prefix of either;
                        // otherwise pick alt 0 (the search's natural
                        // first descent).
                        let chosen = if is_strict_prefix(pos, ctx.p1) {
                            ctx.p1[pos.len()]
                        } else if is_strict_prefix(pos, ctx.p2) {
                            ctx.p2[pos.len()]
                        } else {
                            0
                        };
                        if chosen < ch.len() {
                            pos.push(chosen);
                            walk(&ch[chosen], pos, ctx);
                            pos.pop();
                        }
                    } else {
                        for (i, child) in ch.iter().enumerate() {
                            if ctx.done { break; }
                            pos.push(i);
                            walk(child, pos, ctx);
                            pos.pop();
                        }
                    }
                }
            }
        }
        let mut ctx = Ctx {
            p1, p2, pick_one_is_sum,
            visited_p1: false, visited_p2: false,
            count: 0, done: false,
        };
        let mut pos: Vec<usize> = Vec::new();
        walk(ast, &mut pos, &mut ctx);
        ctx.count
    }

    let timing = std::env::var_os("LOGIC_BOX_TIMING").is_some();
    let mut matrix = Matrix::try_from(formula)?;
    if timing && boxctx.is_some() { eprintln!("[box-timing] parse done at {:?}", job_start.elapsed()); }
    // Box-aware search (`boxes` backend, box-aware paths): the matrix search
    // runs on the collapsed NNF and `BoxAwareController` prunes prefixes by
    // the box tables; the drainer decorates each uncovered path with the
    // call-argument values of the tables' witness.
    type Witness = Arc<dyn Fn(&[Lit]) -> Option<Vec<Lit>> + Send + Sync>;
    let (box_tables, box_witness_for_drainer, box_names): (Option<Arc<BoxTables>>, Option<Witness>, Option<Vec<String>>) = match &boxctx {
        Some(ctx) => {
            let (t, names, arg_vars) = build_box_tables(ctx, &mut matrix)?;
            if timing { eprintln!("[box-timing] tables built at {:?} ({} calls)", job_start.elapsed(), t.calls.len()); }
            let t = Arc::new(t);
            (Some(t.clone()), Some(box_witness(t, arg_vars)), Some(names))
        }
        None => (None, None, None),
    };
    // Snapshot of the original NNF needed for lemma-cover sizing
    // (we count leaves on covered paths through the *original*
    // matrix, not the preprocessed one).  Kept separately so the
    // `for_search` consumer doesn't move it.
    let original_nnf_for_lemma = matrix.nnf.clone();

    // If preprocessing is enabled, run Phase 1 UP and use the
    // simplified-and-re-complemented NNF as the search target.  Keep
    // the position map, reconstruction stack, and lemma covers
    // around so the drainer can translate outputs back to the
    // original-NNF positions / variables the UI expects.
    let (target_nnf, pos_map_opt, recon_opt, lemma_covers):
        (NNF, Option<PositionMap>, Option<ReconstructionStack>, and_i_try::matrix::Cover) =
        if preprocess {
            let (search_target, pp) = matrix.preprocess_for_search(complement);
            (search_target, Some(pp.pos_map), Some(pp.recon), pp.lemma_covers)
        } else {
            let raw = if complement { matrix.nnf_complement.clone() } else { matrix.nnf.clone() };
            (raw, None, None, Vec::new())
        };
    // `total_path_count` is the count the UI shows in
    // "all N paths..." messages — it should reflect the *original*
    // formula's matrix (what the user is thinking about), not the
    // possibly-much-smaller preprocessed search target.  For
    // preprocessing-off this equals the search target as before; for
    // preprocessing-on we ignore the preprocessed target's path count
    // and report the original side's path count.
    //
    // Edge case: formulas containing the constant `0` (or whose
    // encoders emit one when a sub-constraint is structurally
    // impossible — e.g. BMC `c_n > n` with `n ≥ 2^w`) put a
    // `Sum([])` somewhere in `F` and a `Prod([])` in `comp(F)`.
    // `Prod([])` annihilates the surrounding `Sum`'s cross-product so
    // the *complement* side ends up with `path_count = 0` while `F`
    // still has many paths.  When the primary side is 0 fall back to
    // the other side so the UI doesn't read "all 0 paths".
    let primary_path_count = if complement {
        matrix.nnf_complement.path_count()
    } else {
        matrix.nnf.path_count()
    };
    let total_path_count = if primary_path_count > 0.0 {
        primary_path_count
    } else if complement {
        matrix.nnf.path_count()
    } else {
        matrix.nnf_complement.path_count()
    };
    let target = target_nnf.clone();
    let vars = box_names.clone().unwrap_or_else(|| matrix.ast.vars.clone());

    // Detect whether preprocessing already reduced the search target
    // to a constant — `Prod([])` (TRUE) means the search will find no
    // paths (so no covers, no uncovered), and `Sum([])` (FALSE) means
    // one empty path which the search will report as uncovered.
    // Surface this state in the snapshot so the UI can show
    // "Preprocessing covered every path in the original matrix" when
    // there are no concrete covers to render.
    let preprocessed_to: Option<String> = if preprocess {
        match &target {
            NNF::Prod(ch) if ch.is_empty() => Some("TRUE".to_string()),
            NNF::Sum(ch)  if ch.is_empty() => Some("FALSE".to_string()),
            _ => None,
        }
    } else {
        None
    };

    // Translation helpers — closures over the optional pos_map.  When
    // pos_map is None (preprocessing disabled) these are identity.
    let pos_map_for_drainer = pos_map_opt;
    let recon_for_drainer = recon_opt;
    let translate_pos = |p: &and_i_try::matrix::Position, pm: &Option<PositionMap>| -> and_i_try::matrix::Position {
        pm.as_ref().and_then(|m| m.translate(p)).unwrap_or_else(|| p.clone())
    };
    let translate_pair = |pair: &and_i_try::matrix::Pair, pm: &Option<PositionMap>| -> and_i_try::matrix::Pair {
        pm.as_ref().and_then(|m| m.translate_pair(pair)).unwrap_or_else(|| pair.clone())
    };

    let params_for_builder = params.clone();
    // `for_nnf_with_cover` enables cover-pair certificates so the UI
    // can display them; `for_nnf` is the cheaper uncovered-only
    // variant that suppresses `Covered` events.  Pick based on the
    // request's `no_cover` flag.
    let want_cover = params.as_ref().is_none_or(|p| !p.no_cover);
    let buffer_size = 64usize;

    // Dispatch by backend.  Single-DFS backends (smart, cdcl, eff,
    // backtrack) use `classify_paths*` directly.  Dual backends
    // (greedy_cdcl, greedy_eff) run `solve_dual_with_cancel` in a
    // spawn_blocking task and stream events through a
    // controller-side `Sender` set up via `with_stream`.
    let (handle, mut rx, cancel) = match backend {
        Backend::Backtrack => {
            let p = params_for_builder.clone();
            match box_tables.clone() {
                Some(t) => target_nnf.classify_paths(buffer_size, move |tx|
                    BoxAwareController::new(default_classify_controller(p, tx), t)),
                None => target_nnf.classify_paths(buffer_size, move |tx| default_classify_controller(p, tx)),
            }
        }
        Backend::Boxes => {
            // Matrix-native boxes: the single-DFS SmartController on the
            // collapsed NNF, with table propagation from the box tables.
            let t = box_tables.clone().ok_or_else(|| "boxes backend: the formula has no box calls".to_string())?;
            let nnf_for_builder = target.clone();
            let p = params_for_builder.clone();
            if want_cover {
                target_nnf.classify_paths(buffer_size, move |tx| {
                    let on_class: DynOnClass = Box::new(move |class, hit_limit|
                        tx.blocking_send((class, hit_limit)).is_ok());
                    BoxAwareController::new(SmartController::for_nnf_with_cover(&nnf_for_builder, p, on_class), t)
                })
            } else {
                target_nnf.classify_paths_uncovered_only(buffer_size, move |tx| {
                    let on_class: DynOnClass = Box::new(move |class, hit_limit|
                        tx.blocking_send((class, hit_limit)).is_ok());
                    BoxAwareController::new(SmartController::for_nnf(&nnf_for_builder, p, on_class), t)
                })
            }
        }
        Backend::Smart => {
            let nnf_for_builder = target.clone();
            let p = params_for_builder.clone();
            if want_cover {
                target_nnf.classify_paths(buffer_size, move |tx| {
                    let on_class: DynOnClass = Box::new(move |class, hit_limit|
                        tx.blocking_send((class, hit_limit)).is_ok());
                    SmartController::for_nnf_with_cover(&nnf_for_builder, p, on_class)
                })
            } else {
                target_nnf.classify_paths_uncovered_only(buffer_size, move |tx| {
                    let on_class: DynOnClass = Box::new(move |class, hit_limit|
                        tx.blocking_send((class, hit_limit)).is_ok());
                    SmartController::for_nnf(&nnf_for_builder, p, on_class)
                })
            }
        }
        Backend::Cdcl => {
            let nnf_for_builder = target.clone();
            let p = params_for_builder.clone();
            if want_cover {
                target_nnf.classify_paths(buffer_size, move |tx| {
                    let on_class: DynOnClass = Box::new(move |class, hit_limit|
                        tx.blocking_send((class, hit_limit)).is_ok());
                    CdclController::for_nnf_with_cover(&nnf_for_builder, p, on_class)
                })
            } else {
                target_nnf.classify_paths_uncovered_only(buffer_size, move |tx| {
                    let on_class: DynOnClass = Box::new(move |class, hit_limit|
                        tx.blocking_send((class, hit_limit)).is_ok());
                    CdclController::for_nnf(&nnf_for_builder, p, on_class)
                })
            }
        }
        Backend::Eff => {
            // matrix.eff: CDCL inner + EffectiveCountWrapper, no
            // dual framework.  Always use the positions-ON engine
            // (`classify_paths_with_nnf`) regardless of `want_cover`
            // because `EffectiveCountWrapper::sum_ord` re-orders Sum
            // children — without positions tracked by the engine, the
            // drainer's fallback (`positions_on_path` walking
            // declaration-order) would mis-align path entries to
            // subtrees and panic on non-trivial formulas.  The
            // inner CdclController still picks cover-mode vs
            // uncovered-only based on `want_cover`; only the engine
            // tracks positions in both cases.  `_with_nnf` passes the
            // engine's own NNF clone to the builder so the
            // `EffectiveCountIndex`'s pointer-keyed lookups line up
            // with the &NNF refs the engine passes via sum_ord /
            // prod_ord.
            use and_i_try::dual::effective_count::{EffectiveCountIndex, EffectiveCounts};
            use and_i_try::dual::path_effective::EffectiveCountWrapper;
            let p = params_for_builder.clone();
            target_nnf.classify_paths_with_nnf(buffer_size, move |nnf_ref, tx| {
                let on_class: DynOnClass = Box::new(move |class, hit_limit|
                    tx.blocking_send((class, hit_limit)).is_ok());
                let cdcl = if want_cover {
                    CdclController::for_nnf_with_cover(nnf_ref, p, on_class)
                } else {
                    CdclController::for_nnf(nnf_ref, p, on_class)
                };
                let idx = EffectiveCountIndex::build(nnf_ref);
                let counts = EffectiveCounts::new(&idx);
                EffectiveCountWrapper::new(cdcl, idx, counts)
            })
        }
        Backend::GreedyCdcl | Backend::GreedyEff => {
            spawn_dual_classify_job(backend, target_nnf.clone(), buffer_size)
        }
    };
    let my_gen = {
        let mut job = job_state.lock().unwrap();
        job.cancel = Some(cancel);
        job.total_path_count = total_path_count;
        // Use the timer started at the very top of this function so
        // preprocessing + search-setup are included in `elapsed_secs`
        // (the UI's "at N paths/s in T ms" reading) — unless a pre-stage
        // (`hydra_then_boxes`) started the clock earlier.
        if job.start_time.is_none() { job.start_time = Some(job_start); }
        job.preprocessed = preprocess;
        job.snapshot.preprocessed_to = preprocessed_to;
        job.generation
    };

    let js = job_state.clone();
    tokio::spawn(async move {
        while let Some((class, hit_limit)) = rx.recv().await {
            // Drainer needs the lock to update the snapshot.  Recover
            // gracefully if a previous iteration poisoned the mutex
            // (e.g. by panicking inside `positions_on_path` /
            // `lits_on_path` on a re-ordered DFS path emission — see
            // `bug_note` below).  Using `into_inner()` here is safe
            // because we always re-acquire the lock and write
            // valid state below; any partial write from the
            // panicking iteration is overwritten.
            let mut job = match js.lock() {
                Ok(g)  => g,
                Err(p) => p.into_inner(),
            };
            if job.generation != my_gen { break; }   // a newer job owns this state
            // Catch panics inside the per-event processing so a
            // single bad event (e.g. an Uncovered ProdPath that
            // doesn't resolve under declaration-order
            // `positions_on_path`, which happens for re-ordered DFS
            // emissions from the Effective layer / dual configs)
            // doesn't take down the whole drainer and poison the
            // mutex for every future status poll.  On panic, we set
            // an error on the job, mark it not-running, and stop
            // draining.
            //
            // bug_note: The proper fix is to plumb positions through
            // `PathsClass::Uncovered` from the engines that have
            // them (positions-ON DFS), or to make
            // `positions_on_path` / `lits_on_path` re-order-aware.
            // For now this turns a hard crash into a soft error.
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            match class {
                PathsClass::Covered(cp) => {
                    let cover_count = target.prefix_cover_count(&cp.prefix);
                    // Translate pair and prefix back to original-NNF positions.
                    let pair = translate_pair(&cp.cover, &pos_map_for_drainer);
                    let prefix: Vec<and_i_try::matrix::Position> = cp.prefix.iter()
                        .map(|p| translate_pos(p, &pos_map_for_drainer))
                        .collect();
                    let key = pair_key(&pair);
                    let len = prefix.len();
                    let snap = &mut job.snapshot;
                    snap.total_prefix_count += 1;
                    snap.classified_count += cover_count;
                    let gi = if let Some(&gi) = snap.group_map.get(&key) {
                        gi
                    } else {
                        let gi = snap.cover_groups.len();
                        snap.group_map.insert(key, gi);
                        snap.cover_groups.push(CoverGroup {
                            pair,
                            count: 0,
                            prefix_length_min: usize::MAX,
                            prefix_length_max: 0,
                            prefixes: Vec::new(),
                        });
                        gi
                    };
                    let g = &mut snap.cover_groups[gi];
                    g.count += 1;
                    g.prefix_length_min = g.prefix_length_min.min(len);
                    g.prefix_length_max = g.prefix_length_max.max(len);
                    if snap.total_prefix_count <= PREFIX_DETAIL_LIMIT {
                        g.prefixes.push(prefix);
                    } else if snap.total_prefix_count == PREFIX_DETAIL_LIMIT + 1 {
                        for grp in &mut snap.cover_groups {
                            grp.prefixes.clear();
                        }
                    }
                }
                PathsClass::Uncovered(up) => {
                    let box_lits: Vec<Lit> = if !up.lits.is_empty() { up.lits.clone() }
                        else { target.lits_on_path(&up.prod_path).iter().map(|&l| l.clone()).collect() };
                    let (keep, extra_lits): (bool, Vec<Lit>) = match &box_witness_for_drainer {
                        None => (true, Vec::new()),
                        Some(f) => match f(&box_lits) { Some(extra) => (true, extra), None => (false, Vec::new()) },
                    };
                    // Use the engine-provided positions and lits when
                    // they're populated (positions-ON engines —
                    // matrix.eff / greedy×eff in particular).  Fall
                    // back to `positions_on_path` / `lits_on_path` when
                    // the engine didn't track them (positions-OFF —
                    // matrix.smart / matrix.cdcl); that fallback is
                    // sound because positions-OFF engines pair with
                    // declaration-order Sum traversal.
                    let raw_positions: and_i_try::matrix::PathPrefix = if !up.positions.is_empty() {
                        up.positions.clone()
                    } else {
                        target.positions_on_path(&up.prod_path)
                    };
                    let translated: and_i_try::matrix::PathPrefix = raw_positions.iter()
                        .map(|p| translate_pos(p, &pos_map_for_drainer))
                        .collect();
                    // Build the displayed witness.  When preprocessing
                    // is on, the search ran on a simplified NNF that
                    // doesn't mention any variable UP pinned — append
                    // the recon stack's literals so the user sees the
                    // full assignment, not just the post-pp residual.
                    //
                    // Recon stores each step as `Unit { var, value }`
                    // where `value` is what the var must equal in the
                    // witness direction (satisfying-F for satisfiability,
                    // falsifying-F for validity).  The matrix-method's
                    // display convention is "user mentally negates the
                    // displayed literals to read the witness", so we
                    // push each recon literal with `neg = value` (the
                    // OPPOSITE of the recon's witness-direction lit).
                    let path_str = if let Some(recon) = &recon_for_drainer {
                        // Build the F-direction witness assignment, then
                        // negate it for display (the UI follows the
                        // "user mentally negates path literals to read
                        // the witness" convention).  Use
                        // `pad_survivors_and_extend` (not raw
                        // `extend_assignment`) because Phase 3's
                        // `Defined` recon steps evaluate their defns
                        // against surviving variables — those must
                        // already be in the assignment before recon
                        // replay.
                        let path_lits: Vec<Lit> = if !up.lits.is_empty() {
                            up.lits.clone()
                        } else {
                            target.lits_on_path(&up.prod_path)
                                .iter().map(|&l| l.clone()).collect()
                        };
                        let mut witness_f: Vec<Lit> = path_lits.iter()
                            .map(|l| l.complement()).collect();
                        recon.pad_survivors_and_extend(&mut witness_f, vars.len() as u32);
                        // Display in target polarity (user negates).
                        let display_lits: Vec<Lit> = witness_f.iter()
                            .map(|l| l.complement())
                            .collect();
                        format_lits(&display_lits, &vars)
                    } else if !up.lits.is_empty() {
                        format_lits(&up.lits, &vars)
                    } else {
                        format_path(&up.prod_path, &target, &vars)
                    };
                    // Box-aware: append the call-argument values the tables fix.
                    let path_str = if extra_lits.is_empty() { path_str } else {
                        let mut all = box_lits.clone();
                        all.extend(extra_lits.iter().cloned());
                        format_lits(&all, &vars)
                    };
                    if keep {
                        job.snapshot.classified_count += 1.0;
                        job.snapshot.uncovered_paths.push(path_str);
                        job.snapshot.uncovered_path_positions.push(translated);
                    }
                }
            }
            if hit_limit { job.snapshot.hit_limit = true; }
            }));
            if let Err(panic_info) = result {
                let msg = if let Some(s) = panic_info.downcast_ref::<&str>() {
                    s.to_string()
                } else if let Some(s) = panic_info.downcast_ref::<String>() {
                    s.clone()
                } else {
                    "drainer event processing panicked (unknown payload type)".to_string()
                };
                job.error = Some(format!(
                    "Internal: backend emitted a path the drainer couldn't \
                     translate — likely a re-ordered Sum traversal from the \
                     Effective layer.  Detail: {}",
                    msg,
                ));
                eprintln!("[web_app drainer] caught panic: {}", msg);
                drop(job);
                // Stop draining — we can't trust further events from
                // this run.  Also break the receiver so the producer
                // notices the drop.
                rx.close();
                break;
            }
            // (job lock dropped at end of arm.)
        }
        let _ = handle.await;
        let mut job = match js.lock() {
            Ok(g)  => g,
            Err(p) => p.into_inner(),
        };
        if job.generation != my_gen { return; }   // a newer job owns this state
        // Append preprocessing-derived lemma covers to the cover-group
        // list.  Their positions are already in the original NNF; for
        // each lemma cover we simulate the matrix-method search's DFS
        // through the original NNF and report the leaf-count at the
        // moment when both endpoints have been visited — i.e. when
        // the search would have detected this cover and backed out.
        // That gives a prefix length in the same ballpark as
        // search-found covers, matching what the paths-view shows
        // for similar covers found by full DFS.  `prefixes` stays
        // empty (no concrete search-derived path-trace to render).
        for pair in lemma_covers {
            let key = pair_key(&pair);
            // SAT direction (complement=true): search ran on comp(F), so
            // Sum acts as pick-one when walking F's NNF.  Validity
            // direction: Prod is pick-one.  Matches the frontend's
            // `coverProdType` rule ('OR' for SAT, 'AND' for validity).
            let leaf_count = dfs_prefix_length_to_cover(
                &original_nnf_for_lemma, &pair.0, &pair.1, complement);
            let snap = &mut job.snapshot;
            let gi = if let Some(&gi) = snap.group_map.get(&key) {
                gi
            } else {
                let gi = snap.cover_groups.len();
                snap.group_map.insert(key, gi);
                snap.cover_groups.push(CoverGroup {
                    pair,
                    count: 0,
                    prefix_length_min: usize::MAX,
                    prefix_length_max: 0,
                    prefixes: Vec::new(),
                });
                gi
            };
            let g = &mut snap.cover_groups[gi];
            g.count += 1;
            g.prefix_length_min = g.prefix_length_min.min(leaf_count);
            g.prefix_length_max = g.prefix_length_max.max(leaf_count);
        }
        job.running = false;
        if job.finished_secs.is_none() { job.finished_secs = job.start_time.map(|t| t.elapsed().as_secs_f64()); }
        let cancelled = job.cancel.as_ref().is_some_and(|c| c.is_cancelled());
        job.cancel = None;
        // On clean completion every path has been classified — even in
        // `no_cover` mode, where `Covered` events are suppressed and the
        // running counter therefore never tracked them.  Backfill to the
        // total so the reported rate reflects reality.
        if !cancelled && !job.snapshot.hit_limit && job.error.is_none() {
            job.snapshot.classified_count = job.total_path_count;
        }
    });
    Ok(())
}

/// Dual-framework backend dispatch: run `solve_dual_with_cancel` on a
/// blocking task, with B's path controller (`CdclDualPathController`
/// or `EffectivePathController`) configured to stream every
/// `PathsClass` event into the returned `Receiver`.  The drainer
/// task in `start_classify_job` then processes those events the
/// same way it does single-DFS events — populating cover groups,
/// uncovered paths, classified counts, etc.
///
/// The returned `PathClassificationHandle`'s cancel signal is wired
/// to `solve_dual_with_cancel`'s `external_cancel` parameter via a
/// short-lived watcher thread, so the UI's Cancel button still
/// works.
fn spawn_dual_classify_job(
    backend: Backend,
    target_nnf: and_i_try::matrix::NNF,
    buffer_size: usize,
) -> (
    tokio::task::JoinHandle<Result<(), Box<dyn std::error::Error + Send>>>,
    tokio::sync::mpsc::Receiver<(and_i_try::matrix::PathsClass, bool)>,
    and_i_try::matrix::PathClassificationHandle,
) {
    use and_i_try::dual::{
        solve_dual_with_cancel, BasicCoverState, CdclDualPathController,
        EffectivePathController, GreedyMaxCoverController, SearchMode,
    };

    let (tx, rx) = tokio::sync::mpsc::channel::<(and_i_try::matrix::PathsClass, bool)>(buffer_size);
    let cancel = and_i_try::matrix::PathClassificationHandle::new();
    // Share the cancel atomic directly — no watcher thread, so the
    // UI's `cancel()` reaches `solve_dual_with_cancel`'s termination
    // loop as fast as `solve_dual_with_cancel` polls it (every few
    // ms; see that function for the timeout).  Previously a 50 ms
    // polling watcher added a tail to cancel propagation, which
    // compounded across rapid re-runs (e.g. backend-selector
    // toggles) and made subsequent dual runs visibly slower until
    // the old run cleaned up.
    let external_cancel = cancel.cancel_flag();

    let handle = tokio::task::spawn_blocking(move || {
        let _ = match backend {
            Backend::GreedyCdcl => {
                let cover = GreedyMaxCoverController::default();
                let path  = CdclDualPathController::<BasicCoverState>::with_stream(tx);
                solve_dual_with_cancel(
                    &target_nnf, cover, path, SearchMode::Satisfiable,
                    external_cancel,
                )
            }
            Backend::GreedyEff | Backend::Boxes => {
                let cover = GreedyMaxCoverController::default();
                let path  = EffectivePathController::<BasicCoverState>::with_stream(tx);
                solve_dual_with_cancel(
                    &target_nnf, cover, path, SearchMode::Satisfiable,
                    external_cancel,
                )
            }
            _ => unreachable!("spawn_dual_classify_job called with non-dual backend"),
        };
        Ok::<(), Box<dyn std::error::Error + Send>>(())
    });
    (handle, rx, cancel)
}

fn reset_and_start(
    job_state: &Arc<Mutex<ClassifyJob>>,
    formula: &str,
    complement: bool,
    params: Option<and_i_try::matrix::PathParams>,
    backend: Backend,
    preprocess: bool,
    boxctx: Option<BoxContext>,
) -> Json<serde_json::Value> {
    {
        let mut job = match job_state.lock() {
            Ok(g)  => g,
            Err(p) => p.into_inner(),
        };
        if let Some(c) = job.cancel.take() { c.cancel(); }
        let generation = job.generation + 1;
        *job = ClassifyJob::default();
        job.generation = generation;
        job.running = true;
        job.is_complement = complement;
    }
    if let Err(e) = start_classify_job(
        job_state.clone(), formula, complement, params, backend, preprocess, boxctx,
    ) {
        let mut job = match job_state.lock() {
            Ok(g)  => g,
            Err(p) => p.into_inner(),
        };
        job.running = false;
        if job.finished_secs.is_none() { job.finished_secs = job.start_time.map(|t| t.elapsed().as_secs_f64()); }
        job.error = Some(e);
    }
    Json(serde_json::json!({ "ok": true }))
}

fn status_handler(job_state: &Arc<Mutex<ClassifyJob>>) -> Json<ClassifyStatusResponse> {
    // Recover from a poisoned mutex — see drainer notes.  A poisoned
    // job-state is still readable: we just risk inconsistent
    // intermediate values, which is fine for a status response.
    let job = match job_state.lock() {
        Ok(g)  => g,
        Err(p) => p.into_inner(),
    };
    Json(classify_status(&job))
}

fn cancel_handler(job_state: &Arc<Mutex<ClassifyJob>>) -> Json<serde_json::Value> {
    let mut job = match job_state.lock() {
        Ok(g)  => g,
        Err(p) => p.into_inner(),
    };
    if let Some(c) = job.cancel.take() { c.cancel(); }
    job.running = false;
        if job.finished_secs.is_none() { job.finished_secs = job.start_time.map(|t| t.elapsed().as_secs_f64()); }
    Json(serde_json::json!({ "ok": true }))
}

async fn valid_handler(
    State(state): State<AppState>,
    Json(req): Json<FormulaRequest>,
) -> Json<serde_json::Value> {
    use and_i_try::matrix::PathParams;
    let params = Some(PathParams {
        uncovered_path_limit: 1,
        paths_class_limit: usize::MAX,
        covered_prefix_limit: usize::MAX,
        no_cover: req.no_cover,
    });
    let backend = parse_backend(&req.backend);
    let backend = if matches!(backend, Backend::Boxes) && !req.box_aware { Backend::GreedyEff } else { backend };
    if matches!(backend, Backend::Boxes) {
        return match build_box_context(&state, &req.formula) {
            // No box calls: nothing for the tables to do — run greedy×eff (the
            // previous default, with preprocessing) exactly as before.
            Ok((_, ctx)) if ctx.calls.is_empty() =>
                reset_and_start(&state.valid_job, &req.formula, false, params, Backend::GreedyEff, /*preprocess=*/ true, None),
            Ok((text, ctx)) => reset_and_start(&state.valid_job, &text, false, params, Backend::Boxes, /*preprocess=*/ false, Some(ctx)),
            Err(e) => Json(serde_json::json!({ "error": e })),
        };
    }
    let formula = match expand_formula(&state, &req.formula) {
        Ok(f) => f,
        Err(e) => return Json(serde_json::json!({ "error": e })),
    };
    reset_and_start(&state.valid_job, &formula, false, params,
                    backend, /*preprocess=*/ true, None)
}

async fn valid_status_handler(State(state): State<AppState>) -> Json<ClassifyStatusResponse> {
    status_handler(&state.valid_job)
}

async fn valid_cancel_handler(State(state): State<AppState>) -> Json<serde_json::Value> {
    cancel_handler(&state.valid_job)
}

async fn paths_handler(
    State(state): State<AppState>,
    Json(req): Json<PathsRequest>,
) -> Json<serde_json::Value> {
    use and_i_try::matrix::PathParams;
    let params = Some(PathParams { paths_class_limit: req.paths_class_limit, ..Default::default() });
    if req.box_aware {
        return match build_box_context(&state, &req.formula) {
            Ok((text, ctx)) => reset_and_start(&state.paths_job, &text, req.complement, params,
                                               Backend::Backtrack, /*preprocess=*/ false, Some(ctx)),
            Err(e) => Json(serde_json::json!({ "error": e })),
        };
    }
    let formula = match expand_formula(&state, &req.formula) {
        Ok(f) => f,
        Err(e) => return Json(serde_json::json!({ "error": e })),
    };
    reset_and_start(&state.paths_job, &formula, req.complement, params,
                    Backend::Backtrack, /*preprocess=*/ false, None)
}

async fn paths_status_handler(State(state): State<AppState>) -> Json<ClassifyStatusResponse> {
    status_handler(&state.paths_job)
}

async fn paths_cancel_handler(State(state): State<AppState>) -> Json<serde_json::Value> {
    cancel_handler(&state.paths_job)
}

async fn satisfiable_handler(
    State(state): State<AppState>,
    Json(req): Json<FormulaRequest>,
) -> Json<serde_json::Value> {
    use and_i_try::matrix::PathParams;
    let params = Some(PathParams {
        uncovered_path_limit: 1,
        paths_class_limit: usize::MAX,
        covered_prefix_limit: usize::MAX,
        no_cover: req.no_cover,
    });
    let backend = parse_backend(&req.backend);
    let backend = if matches!(backend, Backend::Boxes) && !req.box_aware { Backend::GreedyEff } else { backend };
    if matches!(backend, Backend::Boxes) {
        return match build_box_context(&state, &req.formula) {
            // No box calls: nothing for the tables to do — run greedy×eff (the
            // previous default, with preprocessing) exactly as before.
            Ok((_, ctx)) if ctx.calls.is_empty() =>
                hydra_then_boxes(&state, &req.formula, req.formula.clone(), ctx, params, Backend::GreedyEff, /*preprocess=*/ true),
            Ok((text, ctx)) => hydra_then_boxes(&state, &req.formula, text, ctx, params, Backend::Boxes, /*preprocess=*/ false),
            Err(e) => Json(serde_json::json!({ "error": e })),
        };
    }
    let formula = match expand_formula(&state, &req.formula) {
        Ok(f) => f,
        Err(e) => return Json(serde_json::json!({ "error": e })),
    };
    reset_and_start(&state.sat_job, &formula, true, params,
                    backend, /*preprocess=*/ true, None)
}

// ── hydra before the box search ──────────────────────────────────────────────

/// What hydra's structure stages made of the formula.
enum HydraOutcome {
    /// A model: its uncovered path through the collapsed complement matrix
    /// (display polarity, box-call argument values appended) and the leaf
    /// positions, plus the stage's note.
    Sat { path: String, positions: Vec<Vec<usize>>, note: String },
    Unsat { note: String },
    /// No verdict; the note (if any) is a numeric finding the search should prove.
    Fallthrough { note: Option<String> },
}

/// The `boxes` backend's `satisfiable` route: hydra's structure stages on
/// the CNF of the expanded formula first (Cook shape, factoring, XOR), the
/// search (`backend`: the box search with calls, greedy×eff without) only
/// when they reach no verdict.  A stage's model is turned into the
/// path the UI expects — the uncovered path of the collapsed complement
/// matrix that the model falsifies, with the tables' argument values — so
/// the result reads exactly like a searched one.
fn hydra_then_boxes(state: &AppState, original: &str, text: String, ctx: BoxContext, params: Option<and_i_try::matrix::PathParams>, backend: Backend, preprocess: bool) -> Json<serde_json::Value> {
    let job_state = state.sat_job.clone();
    let my_gen = {
        let mut job = match job_state.lock() { Ok(g) => g, Err(p) => p.into_inner() };
        if let Some(c) = job.cancel.take() { c.cancel(); }
        let generation = job.generation + 1;
        *job = ClassifyJob::default();
        job.generation = generation;
        job.running = true;
        job.is_complement = true;
        job.start_time = Some(std::time::Instant::now());
        generation
    };
    let expanded = match expand_formula(state, original) {
        Ok(f) => f,
        Err(e) => {
            let mut job = match job_state.lock() { Ok(g) => g, Err(p) => p.into_inner() };
            job.running = false; job.error = Some(e);
            return Json(serde_json::json!({ "ok": true }));
        }
    };
    let (text_for_stage, ctx_for_stage) = (text.clone(), ctx.clone());
    tokio::spawn(async move {
        let stage = tokio::task::spawn_blocking(move || hydra_stage(&expanded, &text_for_stage, &ctx_for_stage)).await;
        let outcome = match stage {
            Ok(Ok(o)) => o,
            Ok(Err(e)) => { eprintln!("[hydra] stage error, falling through to the box search: {e}"); HydraOutcome::Fallthrough { note: None } }
            Err(e) => { eprintln!("[hydra] stage panicked, falling through to the box search: {e}"); HydraOutcome::Fallthrough { note: None } }
        };
        {
            let mut job = match job_state.lock() { Ok(g) => g, Err(p) => p.into_inner() };
            if job.generation != my_gen { return; }   // a newer job owns this state
            match outcome {
                HydraOutcome::Sat { path, positions, note } => {
                    job.snapshot.uncovered_paths.push(path);
                    job.snapshot.uncovered_path_positions.push(positions);
                    job.snapshot.classified_count = 1.0;
                    job.total_path_count = collapsed_path_count(&text).unwrap_or(0.0);
                    job.solved_by = Some(note);
                    job.running = false;
                    job.finished_secs = job.start_time.map(|t| t.elapsed().as_secs_f64());
                    return;
                }
                HydraOutcome::Unsat { note } => {
                    job.total_path_count = collapsed_path_count(&text).unwrap_or(0.0);
                    job.snapshot.classified_count = job.total_path_count;
                    job.solved_by = Some(note);
                    job.running = false;
                    job.finished_secs = job.start_time.map(|t| t.elapsed().as_secs_f64());
                    return;
                }
                HydraOutcome::Fallthrough { note } => { job.solved_by = note; }
            }
        }
        let boxctx = if ctx.calls.is_empty() { None } else { Some(ctx) };
        if let Err(e) = start_classify_job(job_state.clone(), &text, true, params, backend, preprocess, boxctx) {
            let mut job = match job_state.lock() { Ok(g) => g, Err(p) => p.into_inner() };
            if job.generation != my_gen { return; }
            job.running = false;
            if job.finished_secs.is_none() { job.finished_secs = job.start_time.map(|t| t.elapsed().as_secs_f64()); }
            job.error = Some(e);
        }
    });
    Json(serde_json::json!({ "ok": true }))
}

/// The path count the UI shows for a satisfiable job on `text` (as
/// `start_classify_job` computes it: the complement's, or the formula's own
/// when the complement collapsed to zero paths).
fn collapsed_path_count(text: &str) -> Result<f64, String> {
    let m = and_i_try::matrix::Matrix::try_from(text)?;
    let c = m.nnf_complement.path_count();
    Ok(if c > 0.0 { c } else { m.nnf.path_count() })
}

/// Run hydra's structure stages on the CNF of the expanded formula.
fn hydra_stage(expanded: &str, text: &str, ctx: &BoxContext) -> Result<HydraOutcome, String> {
    use and_i_try::matrix::Matrix;
    let t0 = std::time::Instant::now();
    let m_e = Matrix::try_from(expanded)?;
    let n_base = m_e.ast.vars.len() as i32;
    let mut next_var = n_base + 1;
    let (clauses, nvars) = clausal_cnf(&m_e.nnf, &mut next_var);
    let overlay = |model: Vec<bool>| -> Vec<bool> { model };
    // Cook shapes: a polynomial refutation of a known cardinality structure
    if clauses.len() <= 1_000_000 {
        let shape = and_i_try::cook_pbp::detect_shape(&clauses, nvars);
        if !matches!(shape, and_i_try::cook_pbp::CnfShape::Unknown) {
            return Ok(HydraOutcome::Unsat { note: format!("hydra: Cook shape {} ({:.0} ms)", shape.describe(), t0.elapsed().as_secs_f64() * 1000.0) });
        }
    }
    // factoring: a multiplier with a pinned product, solved numerically
    match and_i_try::factoring::factoring_tactic(nvars, &clauses, 20_000_000) {
        and_i_try::factoring::Tactic::Sat { model, info } => {
            let (path, positions) = path_of_model(&m_e, &overlay(model), text, ctx)?;
            return Ok(HydraOutcome::Sat { path, positions, note: format!("hydra factoring: {} — factored numerically ({:.0} ms)", info.describe(), t0.elapsed().as_secs_f64() * 1000.0) });
        }
        and_i_try::factoring::Tactic::NoFactorPair { info } => {
            return Ok(HydraOutcome::Fallthrough { note: Some(format!("hydra factoring: {} has no factor pair of the circuit's widths (numeric, unproven) — the box search supplies the proof", info.describe())) });
        }
        and_i_try::factoring::Tactic::NotRecognised(_) => {}
    }
    // XOR / parity: pure parity systems are decided by Gaussian elimination
    if clauses.len() <= 5_000_000 {
        match and_i_try::xor_gauss::solve_xor_system(nvars, &clauses, 50_000_000, true) {
            and_i_try::xor_gauss::XorGaussResult::Unsat { by_bcp } => {
                return Ok(HydraOutcome::Unsat { note: format!("hydra xor stage: {} ({:.0} ms)", if by_bcp { "unit propagation refutes the formula" } else { "the XOR system is inconsistent (GF(2) elimination)" }, t0.elapsed().as_secs_f64() * 1000.0) });
            }
            and_i_try::xor_gauss::XorGaussResult::Sat(model) => {
                let (path, positions) = path_of_model(&m_e, &overlay(model), text, ctx)?;
                return Ok(HydraOutcome::Sat { path, positions, note: format!("hydra xor stage: pure-XOR formula solved by Gaussian elimination ({:.0} ms)", t0.elapsed().as_secs_f64() * 1000.0) });
            }
            _ => {}
        }
    }
    Ok(HydraOutcome::Fallthrough { note: None })
}

/// The CNF of an NNF for the structure stages: a formula that is already a
/// conjunction of clauses (a product of sums of literals) is emitted as those
/// clauses — a full Tseitin encoding would hide every clause behind a gate
/// variable and the recognisers would see gates, not the multiplier — and any
/// other subformula is Tseitin-encoded with its gate variable asserted.
fn clausal_cnf(nnf: &and_i_try::matrix::NNF, next_var: &mut i32) -> (Vec<Vec<i32>>, usize) {
    use and_i_try::matrix::NNF;
    let lit = |l: &and_i_try::matrix::Lit| -> i32 { let v = l.var as i32 + 1; if l.neg { -v } else { v } };
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let emit = |n: &NNF, clauses: &mut Vec<Vec<i32>>, next_var: &mut i32| {
        match n {
            NNF::Lit(l) => clauses.push(vec![lit(l)]),
            NNF::Sum(ch) if ch.iter().all(|c| matches!(c, NNF::Lit(_))) =>
                clauses.push(ch.iter().map(|c| if let NNF::Lit(l) = c { lit(l) } else { unreachable!() }).collect()),
            other => { let (root, mut cc) = and_i_try::cadical::tseitin_encode(other, next_var); clauses.append(&mut cc); clauses.push(vec![root]); }
        }
    };
    match nnf {
        NNF::Prod(ch) => for c in ch { emit(c, &mut clauses, next_var); },
        other => emit(other, &mut clauses, next_var),
    }
    let nvars = (*next_var - 1) as usize;
    (clauses, nvars)
}

/// The uncovered path of the collapsed complement matrix that a model of the
/// expanded formula stands for: every variable of the collapsed formula takes
/// its value from the model (a box-call atom from its table on the call's
/// arguments), and the path descends into the false nodes of the complement
/// — one false child of every Prod, every child of a Sum — exactly the path
/// the search would report for this model.  Returns the display string
/// (path literals, then the call arguments the tables fix) and the leaf
/// positions.
fn path_of_model(m_e: &and_i_try::matrix::Matrix, model: &[bool], text: &str, ctx: &BoxContext) -> Result<(String, Vec<Vec<usize>>), String> {
    use and_i_try::matrix::{Matrix, NNF, Lit, format_lits};
    let mut m_c = Matrix::try_from(text)?;
    let (tables, names, arg_vars) = build_box_tables(ctx, &mut m_c)?;
    let atoms: HashMap<u32, usize> = tables.calls.iter().enumerate().map(|(i, c)| (c.atom, i)).collect();
    // values of the collapsed variables: base variables by name, atoms by table
    let mut vals: Vec<Option<bool>> = vec![None; names.len()];
    for (v, name) in names.iter().enumerate() {
        if atoms.contains_key(&(v as u32)) { continue; }
        if let Some(&i) = m_e.ast.var_index.get(name) { vals[v] = model.get(i as usize).copied(); }
    }
    for (v, name) in names.iter().enumerate() {
        if let Some(&i) = atoms.get(&(v as u32)) {
            let c = &tables.calls[i];
            let holds = c.pos.has_live_row(&|u| vals.get(u as usize).copied().flatten());
            let fails = c.neg.has_live_row(&|u| vals.get(u as usize).copied().flatten());
            vals[v] = match (holds, fails) {
                (true, false) => Some(true),
                (false, true) => Some(false),
                _ => return Err(format!("box call {name}: the model does not decide it (holds={holds}, fails={fails})")),
            };
        }
    }
    let asg: Vec<Lit> = vals.iter().enumerate().filter_map(|(v, b)| b.map(|b| if b { Lit::pos(v as u32) } else { Lit::neg(v as u32) })).collect();
    fn walk(n: &NNF, asg: &[Lit], pos: &mut Vec<usize>, positions: &mut Vec<Vec<usize>>, lits: &mut Vec<Lit>) -> Result<(), String> {
        match n {
            NNF::Lit(l) => {
                if n.evaluate(asg) != Ok(false) { return Err("the model does not falsify a path literal of the complement".into()); }
                positions.push(pos.clone()); lits.push(l.clone()); Ok(())
            }
            NNF::Prod(ch) => {
                let k = ch.iter().position(|c| c.evaluate(asg) == Ok(false)).ok_or_else(|| "the model falsifies no child of a Prod node of the complement".to_string())?;
                pos.push(k); let r = walk(&ch[k], asg, pos, positions, lits); pos.pop(); r
            }
            NNF::Sum(ch) => {
                for (k, c) in ch.iter().enumerate() { pos.push(k); let r = walk(c, asg, pos, positions, lits); pos.pop(); r?; }
                Ok(())
            }
        }
    }
    let (mut positions, mut lits) = (Vec::new(), Vec::new());
    walk(&m_c.nnf_complement, &asg, &mut Vec::new(), &mut positions, &mut lits)?;
    // the call arguments the path leaves open, in display polarity (the user
    // negates path literals to read the witness), as the drainer appends them
    let on_path: std::collections::HashSet<u32> = lits.iter().map(|l| l.var).collect();
    let mut all = lits.clone();
    for &v in &arg_vars {
        if !on_path.contains(&v) && let Some(b) = vals[v as usize] { all.push(Lit { var: v, neg: b }); }
    }
    Ok((format_lits(&all, &names), positions))
}

async fn satisfiable_status_handler(State(state): State<AppState>) -> Json<ClassifyStatusResponse> {
    status_handler(&state.sat_job)
}

async fn satisfiable_cancel_handler(State(state): State<AppState>) -> Json<serde_json::Value> {
    cancel_handler(&state.sat_job)
}

// ── CaDiCaL handlers ─────────────────────────────────────────────────────────

fn start_cadical_job(
    job_state: &Arc<Mutex<CaDiCaLJob>>,
    formula: &str,
    is_valid: bool,
) -> Json<serde_json::Value> {
    use and_i_try::matrix::Matrix;

    {
        let mut job = job_state.lock().unwrap();
        if let Some(c) = job.cancel.take() { c.cancel(); }
        *job = CaDiCaLJob::default();
        job.running = true;
    }

    let matrix = match Matrix::try_from(formula) {
        Ok(m) => m,
        Err(e) => {
            let mut job = job_state.lock().unwrap();
            job.running = false;
            job.error = Some(e);
            return Json(serde_json::json!({ "ok": true }));
        }
    };

    let js = job_state.clone();
    let start = std::time::Instant::now();

    if is_valid {
        let vars = matrix.ast.vars.clone();
        let (handle, cancel) = matrix.cadical_valid();
        { job_state.lock().unwrap().cancel = Some(cancel); }
        tokio::spawn(async move {
            let elapsed = match handle.await {
                Ok(Ok(r)) => {
                    let elapsed = start.elapsed().as_secs_f64();
                    let mut job = js.lock().unwrap();
                    let asgn = match &r.result {
                        Ok(()) => None,
                        Err(a) => Some(a.iter().map(|l| (l.var, l.neg)).collect()),
                    };
                    job.result = Some(CaDiCaLJobResult {
                        assignment: asgn,
                        vars: vars.clone(),
                        learned_clauses: r.learned_clauses,
                        elapsed_secs: elapsed,
                    });
                    elapsed
                }
                Ok(Err(e)) => {
                    let elapsed = start.elapsed().as_secs_f64();
                    js.lock().unwrap().error = Some(e.to_string());
                    elapsed
                }
                Err(e) => {
                    let elapsed = start.elapsed().as_secs_f64();
                    js.lock().unwrap().error = Some(format!("task panicked: {}", e));
                    elapsed
                }
            };
            let mut job = js.lock().unwrap();
            job.running = false;
            job.cancel = None;
            // Store elapsed if not already set
            if let Some(ref mut r) = job.result
                && r.elapsed_secs == 0.0 { r.elapsed_secs = elapsed; }
        });
    } else {
        let vars = matrix.ast.vars.clone();
        let (handle, cancel) = matrix.cadical_satisfiable();
        { job_state.lock().unwrap().cancel = Some(cancel); }
        tokio::spawn(async move {
            let elapsed = match handle.await {
                Ok(Ok(r)) => {
                    let elapsed = start.elapsed().as_secs_f64();
                    let mut job = js.lock().unwrap();
                    let asgn = match &r.result {
                        Ok(a) => Some(a.iter().map(|l| (l.var, l.neg)).collect()),
                        Err(()) => None,
                    };
                    job.result = Some(CaDiCaLJobResult {
                        assignment: asgn,
                        vars: vars.clone(),
                        learned_clauses: r.learned_clauses,
                        elapsed_secs: elapsed,
                    });
                    elapsed
                }
                Ok(Err(e)) => {
                    let elapsed = start.elapsed().as_secs_f64();
                    js.lock().unwrap().error = Some(e.to_string());
                    elapsed
                }
                Err(e) => {
                    let elapsed = start.elapsed().as_secs_f64();
                    js.lock().unwrap().error = Some(format!("task panicked: {}", e));
                    elapsed
                }
            };
            let mut job = js.lock().unwrap();
            job.running = false;
            job.cancel = None;
            if let Some(ref mut r) = job.result
                && r.elapsed_secs == 0.0 { r.elapsed_secs = elapsed; }
        });
    }

    Json(serde_json::json!({ "ok": true }))
}

async fn cadical_valid_handler(
    State(state): State<AppState>,
    Json(req): Json<FormulaRequest>,
) -> Json<serde_json::Value> {
    let formula = match expand_formula(&state, &req.formula) {
        Ok(f) => f,
        Err(e) => return Json(serde_json::json!({ "error": e })),
    };
    start_cadical_job(&state.cadical_valid_job, &formula, true)
}

async fn cadical_valid_status_handler(State(state): State<AppState>) -> Json<CaDiCaLStatusResponse> {
    let job = state.cadical_valid_job.lock().unwrap();
    Json(CaDiCaLStatusResponse { result: job.result.clone(), running: job.running, error: job.error.clone() })
}

async fn cadical_valid_cancel_handler(State(state): State<AppState>) -> Json<serde_json::Value> {
    let mut job = state.cadical_valid_job.lock().unwrap();
    if let Some(c) = job.cancel.take() { c.cancel(); }
    job.running = false;
    Json(serde_json::json!({ "ok": true }))
}

async fn cadical_sat_handler(
    State(state): State<AppState>,
    Json(req): Json<FormulaRequest>,
) -> Json<serde_json::Value> {
    let formula = match expand_formula(&state, &req.formula) {
        Ok(f) => f,
        Err(e) => return Json(serde_json::json!({ "error": e })),
    };
    start_cadical_job(&state.cadical_sat_job, &formula, false)
}

async fn cadical_sat_status_handler(State(state): State<AppState>) -> Json<CaDiCaLStatusResponse> {
    let job = state.cadical_sat_job.lock().unwrap();
    Json(CaDiCaLStatusResponse { result: job.result.clone(), running: job.running, error: job.error.clone() })
}

async fn cadical_sat_cancel_handler(State(state): State<AppState>) -> Json<serde_json::Value> {
    let mut job = state.cadical_sat_job.lock().unwrap();
    if let Some(c) = job.cancel.take() { c.cancel(); }
    job.running = false;
    Json(serde_json::json!({ "ok": true }))
}

// ── Main ──────────────────────────────────────────────────────────────────────

/// Thread stack size for the runtime: the path search nests a frame set
/// per Sum child it descends into (`traverse_sum`), so deep formulas need
/// far more than the 2 MB default.  Virtual reservation only; pages are
/// committed as touched.
const THREAD_STACK: usize = 256 << 20;

fn main() {
    tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .thread_stack_size(THREAD_STACK)
        .max_blocking_threads(64)
        .build()
        .expect("tokio runtime")
        .block_on(async_main());
}

async fn async_main() {
    let server_root = std::env::var("SERVER_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|_| std::env::current_dir().expect("cannot determine working directory"));

    println!("Library root: {}", server_root.join("lib").display());

    let mut default_libs = Vec::new();
    let expr_path = server_root.join("lib").join("expr.jq");
    if let Ok(raw) = std::fs::read_to_string(&expr_path) {
        println!("Auto-loaded: {}", expr_path.display());
        match lib_entry_from_raw("expr.jq", &raw) {
            Ok(entry) => default_libs.push(entry),
            Err(e) => eprintln!("expr.jq: {e}"),
        }
    }

    let state = AppState {
        jq_libs: Arc::new(Mutex::new(default_libs)),
        compiled_boxes: Arc::new(Mutex::new(Vec::new())),
        compiled_libs: Arc::new(Mutex::new(HashMap::new())),
        server_root,
        valid_job: Arc::new(Mutex::new(ClassifyJob::default())),
        sat_job:   Arc::new(Mutex::new(ClassifyJob::default())),
        paths_job: Arc::new(Mutex::new(ClassifyJob::default())),
        cadical_valid_job: Arc::new(Mutex::new(CaDiCaLJob::default())),
        cadical_sat_job:   Arc::new(Mutex::new(CaDiCaLJob::default())),
    };
    {
        for st in ensure_boxes_compiled(&state, &loaded_paths(&state), &[], BoxesCompileRequest::default_max(), BoxesCompileRequest::default_timeout()).await {
            if let Some(e) = st.get("error").and_then(|e| e.as_str()) { eprintln!("{}: box: {e}", st["lib"].as_str().unwrap_or("")); }
        }
    }

    let cors = CorsLayer::new()
        .allow_origin(Any)
        .allow_methods([Method::GET, Method::POST, Method::PUT, Method::DELETE])
        .allow_headers(Any);

    // Optional static-file serving for the pre-built frontend.  When the env
    // var `STATIC_DIR` is set and the directory exists, serve it as a
    // fallback — API routes above still take precedence.  This is how the
    // Docker image bundles the vite output alongside the Rust binary and
    // runs everything on a single port.
    let static_dir = std::env::var("STATIC_DIR").ok()
        .map(std::path::PathBuf::from)
        .filter(|p| p.is_dir());

    let mut app = Router::new()
        .route("/simplify",          post(simplify_handler))
        .route("/valid",             get(valid_status_handler).post(valid_handler))
        .route("/valid/cancel",      post(valid_cancel_handler))
        .route("/satisfiable",       get(satisfiable_status_handler).post(satisfiable_handler))
        .route("/satisfiable/cancel",post(satisfiable_cancel_handler))
        .route("/paths",             get(paths_status_handler).post(paths_handler))
        .route("/paths/cancel",      post(paths_cancel_handler))
        .route("/cadical/valid",        get(cadical_valid_status_handler).post(cadical_valid_handler))
        .route("/cadical/valid/cancel", post(cadical_valid_cancel_handler))
        .route("/cadical/sat",          get(cadical_sat_status_handler).post(cadical_sat_handler))
        .route("/cadical/sat/cancel",   post(cadical_sat_cancel_handler))
        .route("/boxes/export",         post(boxes_export_handler))
        .route("/jq",          post(jq_handler))
        .route("/jq-lib",      get(jq_lib_list_handler)
                                   .post(jq_lib_load_handler)
                                   .put(jq_lib_save_handler)
                                   .delete(jq_lib_unload_handler))
        .route("/jq-lib/file",  delete(jq_lib_delete_handler))
        .route("/jq-lib/files", get(jq_lib_files_handler))
        .route("/expand",        post(expand_handler))
        .route("/boxes",         get(boxes_list_handler))
        .route("/boxes/compile", post(boxes_compile_handler))
        .route("/boxes/table",   get(boxes_table_handler).delete(boxes_delete_handler))
        .route("/examples",    get(load_examples_handler).post(save_examples_handler))
        .with_state(state);

    if let Some(dir) = &static_dir {
        println!("Serving static files from {}", dir.display());
        app = app.fallback_service(
            tower_http::services::ServeDir::new(dir)
                .append_index_html_on_directories(true)
                .fallback(tower_http::services::ServeFile::new(dir.join("index.html"))),
        );
    }

    let app = app.layer(cors);

    let port: u16 = std::env::var("PORT").ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(3001);
    let bind = format!("0.0.0.0:{}", port);
    let listener = tokio::net::TcpListener::bind(&bind).await.unwrap();
    println!("Rust service listening on http://localhost:{}", port);
    axum::serve(listener, app).await.unwrap();
}

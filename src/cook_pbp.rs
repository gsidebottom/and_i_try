//! Cook-style polynomial PB proof emission for structured CNFs.
//!
//! STANDALONE structural prover — NOT part of eff's matrix-method search.
//! It pattern-matches the raw CNF and emits a Cook-1976-style PB +
//! extension-variable proof; `--emit-cook-pbp` short-circuits *before* any
//! search and never touches the NNF / arena / EffectiveCount machinery.
//! The matrix method's *own* UNSAT proof is the cover certificate
//! (`--emit-cover`, see `doc/cover_certify.md`); this is a different,
//! strictly stronger proof system (cutting-planes + extension).
//!
//! For inputs matching the **PHP** (pigeon-hole) or **RoundRobin**
//! cardinality shape, this module emits VeriPB-verifiable polynomial-size
//! UNSAT proofs.  See:
//!   - `tools/cook_php_proof.py` (original Python prototype),
//!   - `tools/cook_rr_proof.py`,
//!   - `doc/cook_php_walkthrough.md` for the proof construction.
//!
//! ## Public API
//!
//! ```ignore
//! use and_i_try::cook_pbp::{detect_shape, CnfShape, emit_proof};
//!
//! let shape = detect_shape(&clauses);
//! match shape {
//!     CnfShape::Php { n, m } => { /* emit Cook PHP proof */ }
//!     CnfShape::RoundRobin { n_teams, n_days } => { /* emit Cook RR proof */ }
//!     CnfShape::Unknown => { /* fall back */ }
//! }
//! emit_proof(&shape, &mut writer)?;
//! ```
//!
//! ## Detection
//!
//! [`detect_shape`] inspects the input CNF and returns the canonical
//! shape if it matches PHP or RoundRobin's standard SAT-competition
//! encoding.  Detection is *exact*: the CNF must match the byte layout
//! the Python generators produce (also matches the official
//! benchmarks for the RoundRobin family).
//!
//! ## Emission
//!
//! For each detected shape, the proof structure follows Cook 1976 +
//! the at-most-1-from-pairwise-mutex subroutine.  See the module's
//! `emit_php` / `emit_roundrobin` functions for details.

#![allow(clippy::needless_range_loop)]

use std::io::{self, Write};

// ─── Shape detection ───────────────────────────────────────────────────────

/// Recognised structural shapes for which we have polynomial proofs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CnfShape {
    /// PHP-N-M: N pigeons, M holes (N > M).  Variables `(i-1)*M + j`
    /// for pigeon i ∈ [1, N], hole j ∈ [1, M].  Clauses in load order:
    /// N pigeon clauses, then for each hole h ∈ [1, M] the C(N, 2)
    /// pairwise mutex clauses in lex pair-of-pigeons order.
    Php { n: usize, m: usize },
    /// RoundRobin: n teams × d days.  Variables `pair_idx * d + day + 1`
    /// where `pair_idx` is the 0-indexed lex position of pair (i, j)
    /// with i < j ∈ [0, n).  Clauses in per-pair blocks
    /// (1 pigeon + C(d, 2) pair-day mutex), then per (team, day) ×
    /// C(n-1, 2) team-day mutex.  Matches the official
    /// `RoundRobin_n*_d*.cnf` benchmarks byte-for-byte.
    RoundRobin { n_teams: usize, n_days: usize },
    /// Generic embedded pigeonhole (P disjoint at-least-one clauses + S
    /// complete slot-mutex cliques, P > S).  Generalises PHP/RoundRobin
    /// to e.g. MVRoundRobin; carries the extracted structure because the
    /// variable layout is read from the CNF, not canonical.
    EmbeddedPigeonhole(EmbeddedPigeonhole),
    /// Clique-coloring: a graph asserted to contain a K-clique yet be
    /// C-colorable, K > C.  A *two-level* (clique-membership × coloring)
    /// cardinality structure whose pigeonhole lives at the composed
    /// clique-slot → color level.  Carries the extracted clique/color
    /// clause vars; proved by composing the two layers (see
    /// `emit_clique_coloring`).
    CliqueColoring(CliqueColoring),
    /// Mutilated chessboard / bipartite perfect-matching infeasibility: each
    /// square has an exactly-one over incident domino edges (all-positive
    /// at-least-1 + pairwise mutexes), every edge var sits in two squares,
    /// the square graph is bipartite, and the two sides are imbalanced
    /// (W > B) — so no perfect matching exists.  Carries the extracted
    /// structure; proved by the two-sided cardinality argument.
    MutilatedChessboard(MutilatedChessboard),
    /// No matching shape detected.
    Unknown,
}

impl CnfShape {
    /// Human-readable description used in proof comments and CLI output.
    pub fn describe(&self) -> String {
        match self {
            CnfShape::Php { n, m } => format!("PHP-{}-{}", n, m),
            CnfShape::RoundRobin { n_teams, n_days } => {
                format!("RoundRobin n={} d={}", n_teams, n_days)
            }
            CnfShape::EmbeddedPigeonhole(ep) => format!(
                "embedded pigeonhole {}x{}",
                ep.pigeon_ids.len(),
                ep.holes.len()
            ),
            CnfShape::CliqueColoring(cc) => format!(
                "clique-coloring K={} N={} C={}",
                cc.clique.len(),
                cc.color.len(),
                cc.color.first().map_or(0, |v| v.len())
            ),
            CnfShape::MutilatedChessboard(mc) => format!(
                "mutilated chessboard {}>{}", mc.w, mc.b
            ),
            CnfShape::Unknown => "Unknown".into(),
        }
    }
}

/// Try to recognise the input CNF as a known structural shape.
///
/// PHP detection: first `n` clauses are arity-`m` disjunctions of
/// `(i-1)*m + 1..=i*m` (one per pigeon), followed by `m * C(n,2)`
/// binary mutex clauses in the expected order.  Returns `Php { n, m }`
/// if the CNF matches byte-exactly.
///
/// RoundRobin detection: looks for the per-pair block structure
/// (pigeon + C(d, 2) pair-day mutex per pair) followed by team-day
/// mutex.  Returns `RoundRobin { n_teams, n_days }` if matching.
///
/// Returns [`CnfShape::Unknown`] otherwise.  Detection is O(clauses).
pub fn detect_shape(clauses: &[Vec<i32>], nvars: usize) -> CnfShape {
    if let Some(s) = detect_php(clauses, nvars) {
        return s;
    }
    if let Some(s) = detect_roundrobin(clauses, nvars) {
        return s;
    }
    if let Some(ep) = detect_embedded_pigeonhole(clauses, nvars) {
        return CnfShape::EmbeddedPigeonhole(ep);
    }
    if let Some(cc) = detect_clique_coloring(clauses, nvars) {
        return CnfShape::CliqueColoring(cc);
    }
    if let Some(mc) = detect_mutilated_chessboard(clauses, nvars) {
        return CnfShape::MutilatedChessboard(mc);
    }
    CnfShape::Unknown
}

/// Heuristic structural test used to *route the `eff` visit-order policy*
/// (not for proof emission).  Returns `true` when the CNF looks like an
/// "exactly-one" cardinality CSP — PHP, RoundRobin, MVRoundRobin,
/// scheduling, graph-colouring-style encodings — i.e. its at-least-one
/// constraints (all-positive clauses of arity ≥ 2) are pairwise
/// variable-DISJOINT (a genuine partition of objects into value groups),
/// and the remaining clauses are overwhelmingly binary at-most-one
/// mutexes.
///
/// These are exactly the highly-symmetric, structured instances where the
/// matrix method's EffectiveCount (path-count) ordering dominates and
/// conflict-driven VSIDS only wastes search effort — so `bin/sat.rs`
/// routes them to pure EffectiveCount instead of the default
/// VSIDS-alternating portfolio.  This generalises past byte-exact
/// PHP/RoundRobin matching: it catches MVRoundRobin and unseen
/// cardinality families too.
///
/// Crucially it does NOT fire on arithmetic/circuit formulas (ezfact,
/// tseitin, the x9 circuit family): their XOR/gate clauses are
/// mixed-polarity and their positive clauses overlap heavily, so the
/// disjoint-partition test fails and they keep the VSIDS portfolio.
/// O(total literals).
pub fn is_exactly_one_csp(clauses: &[Vec<i32>]) -> bool {
    use std::collections::HashSet;
    let mut seen: HashSet<i32> = HashSet::new();
    let mut at_least_one = 0usize;
    let mut non_alo = 0usize;
    let mut bin_neg_mutex = 0usize;
    for c in clauses {
        let all_pos = c.len() >= 2 && c.iter().all(|&l| l > 0);
        if all_pos {
            at_least_one += 1;
            // Reject if this at-least-one clause shares a variable with a
            // *previous* one — then the at-least-one clauses don't form a
            // partition, so it isn't an exactly-one CSP.  (Within-clause
            // dups are harmless: we test against `seen` before inserting
            // any of this clause's vars.)
            for &l in c {
                if seen.contains(&l.abs()) {
                    return false;
                }
            }
            for &l in c {
                seen.insert(l.abs());
            }
        } else {
            non_alo += 1;
            if c.len() == 2 && c.iter().all(|&l| l < 0) {
                bin_neg_mutex += 1;
            }
        }
    }
    // Need a real partition (≥ 2 disjoint groups) and the rest of the
    // formula must be ~all at-most-one mutexes (the cardinality skeleton).
    if at_least_one < 2 {
        return false;
    }
    if non_alo > 0 && (bin_neg_mutex as f64) / (non_alo as f64) < 0.9 {
        return false;
    }
    true
}

fn detect_php(clauses: &[Vec<i32>], nvars: usize) -> Option<CnfShape> {
    // PHP-N-M requires nvars = N*M.  First clause is pigeon 1 (vars 1..=M).
    if clauses.is_empty() { return None; }
    let m = clauses[0].len();
    if m < 2 { return None; }
    if !nvars.is_multiple_of(m) { return None; }
    let n = nvars / m;
    if n <= m { return None; }   // PHP UNSAT requires N > M
    // Expected clause count: N pigeons + M * C(N, 2) mutex.
    let expected_n_clauses = n + m * (n * (n - 1) / 2);
    if clauses.len() != expected_n_clauses { return None; }
    // Check N pigeon clauses.
    for i in 1..=n {
        let want: Vec<i32> = (1..=m).map(|j| ((i - 1) * m + j) as i32).collect();
        if clauses[i - 1] != want { return None; }
    }
    // Check mutex clauses: for each hole h ∈ [1, M], for each pair (p1, p2) lex.
    let mut idx = n;
    for h in 1..=m {
        for p1 in 1..=n {
            for p2 in (p1 + 1)..=n {
                let want = vec![-(((p1 - 1) * m + h) as i32),
                                -(((p2 - 1) * m + h) as i32)];
                if clauses.get(idx) != Some(&want) { return None; }
                idx += 1;
            }
        }
    }
    Some(CnfShape::Php { n, m })
}

fn detect_roundrobin(clauses: &[Vec<i32>], nvars: usize) -> Option<CnfShape> {
    // First clause: pigeon 1 = vars 1..=d (one var per day).
    if clauses.is_empty() { return None; }
    let d = clauses[0].len();
    if d < 1 { return None; }
    // nvars = n_pairs * d.  Find n such that nvars = C(n, 2) * d.
    if !nvars.is_multiple_of(d) { return None; }
    let n_pairs = nvars / d;
    // n_pairs = n*(n-1)/2 → solve for n: n = (1 + sqrt(1 + 8*n_pairs)) / 2
    let disc = 1 + 8 * n_pairs;
    let n_teams_f = ((1.0 + (disc as f64).sqrt()) / 2.0) as usize;
    if n_teams_f * (n_teams_f - 1) / 2 != n_pairs { return None; }
    let n = n_teams_f;
    if n < 2 { return None; }
    // Expected clauses: n_pairs * (1 + C(d, 2)) [per-pair blocks]
    //                 + n * d * C(n-1, 2)        [team-day mutex]
    let pair_block = 1 + d * (d - 1) / 2;
    let team_day = n * d * ((n - 1) * (n - 2) / 2);
    let expected = n_pairs * pair_block + team_day;
    if clauses.len() != expected { return None; }
    // Verify the per-pair blocks.
    let mut idx = 0;
    for p in 0..n_pairs {
        let want_pigeon: Vec<i32> = (0..d).map(|k| (p * d + k + 1) as i32).collect();
        if clauses.get(idx) != Some(&want_pigeon) { return None; }
        idx += 1;
        for k1 in 0..d {
            for k2 in (k1 + 1)..d {
                let want = vec![-((p * d + k1 + 1) as i32),
                                -((p * d + k2 + 1) as i32)];
                if clauses.get(idx) != Some(&want) { return None; }
                idx += 1;
            }
        }
    }
    // Verify the team-day mutex blocks.
    let pairs: Vec<(usize, usize)> = (0..n).flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
        .collect();
    let pair_idx_of = |i: usize, j: usize| -> usize {
        let (i, j) = if i < j { (i, j) } else { (j, i) };
        pairs.iter().position(|&(a, b)| a == i && b == j).unwrap()
    };
    for t in 0..n {
        let mut matches_of_t: Vec<usize> = (0..n_pairs)
            .filter(|&pi| { let (a, b) = pairs[pi]; a == t || b == t })
            .collect();
        matches_of_t.sort();
        for k in 0..d {
            for i in 0..matches_of_t.len() {
                for j in (i + 1)..matches_of_t.len() {
                    let pi = matches_of_t[i];
                    let pj = matches_of_t[j];
                    let _ = pair_idx_of;   // (helper unused; kept for parity)
                    let want = vec![-((pi * d + k + 1) as i32),
                                    -((pj * d + k + 1) as i32)];
                    if clauses.get(idx) != Some(&want) { return None; }
                    idx += 1;
                }
            }
        }
    }
    Some(CnfShape::RoundRobin { n_teams: n, n_days: d })
}

// ─── Proof emission ────────────────────────────────────────────────────────

/// Emit a VeriPB-format polynomial proof for the given shape into `w`.
/// Returns an error if the shape is `Unknown`.
pub fn emit_proof<W: Write>(
    shape: &CnfShape,
    n_clauses: usize,
    w: &mut W,
) -> io::Result<()> {
    match shape {
        CnfShape::Php { n, m } => emit_php(*n, *m, n_clauses, w),
        CnfShape::RoundRobin { n_teams, n_days } => {
            emit_roundrobin(*n_teams, *n_days, n_clauses, w)
        }
        CnfShape::EmbeddedPigeonhole(ep) => {
            emit_embedded_pigeonhole(ep, n_clauses, w)
        }
        CnfShape::CliqueColoring(cc) => emit_clique_coloring(cc, n_clauses, w),
        CnfShape::MutilatedChessboard(mc) => emit_mutilated_chessboard(mc, n_clauses, w),
        CnfShape::Unknown => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "cannot emit Cook proof for Unknown shape",
        )),
    }
}

// ─── PHP emitter ────────────────────────────────────────────────────────────
//
// Cook 1976 PHP construction.  See `tools/cook_php_proof.py` for the
// reference Python implementation we're porting.

/// One reduction layer's tracking state.  Variable names + ConstraintIDs
/// for derived pigeon and mutex clauses.
struct PhpLayer {
    n_pigeons: usize,
    n_holes: usize,
    /// Build the layer's variable name for pigeon i (1-indexed) hole j (1-indexed).
    name: Box<dyn Fn(usize, usize) -> String>,
    /// Pigeon clause ConstraintID, one per pigeon.
    pigeon: Vec<usize>,                 // pigeon[i-1] = ID of pigeon i's clause
    /// Mutex ConstraintID for pigeons (i, j) at hole k.  Keys: (min(i,j), max(i,j), k).
    mutex: std::collections::HashMap<(usize, usize, usize), usize>,
}

fn emit_php<W: Write>(n: usize, m: usize, n_clauses: usize, w: &mut W) -> io::Result<()> {
    assert!(n > m && m >= 2, "PHP-{}-{} not UNSAT or out of range", n, m);
    writeln!(w, "pseudo-Boolean proof version 3.0")?;
    writeln!(w, "% Cook 1976 PHP-{}-{} via extension variables.", n, m)?;
    writeln!(w, "f {};", n_clauses)?;
    writeln!(w)?;

    let mut cur = n_clauses;

    // Layer 0: original CNF.
    let m0 = m;
    let mut layer = PhpLayer {
        n_pigeons: n,
        n_holes: m,
        name: Box::new(move |i, j| format!("x{}", (i - 1) * m0 + j)),
        pigeon: (1..=n).collect(),
        mutex: {
            let mut h = std::collections::HashMap::new();
            // Mutex layout in CNF: for each hole k, for each (i, j) with i<j, lex.
            let n_pigeon_clauses = n;
            let mut idx = n_pigeon_clauses;
            for k in 1..=m {
                for i in 1..=n {
                    for j in (i + 1)..=n {
                        idx += 1;
                        h.insert((i, j, k), idx);
                    }
                }
            }
            h
        },
    };

    // Apply M-2 Cook reductions until we hit PHP-(n-m+2)-2.
    let mut layer_idx = 0;
    while layer.n_holes > 2 {
        layer_idx += 1;
        let (new_layer, new_cur) = emit_layer_reduction(&layer, layer_idx, cur, w)?;
        cur = new_cur;
        layer = new_layer;
    }

    // Closure step.
    cur = emit_closure(&layer, cur, w)?;
    let _ = cur;

    writeln!(w, "rup >= 1 ;")?;
    writeln!(w, "output NONE;")?;
    writeln!(w, "conclusion UNSAT : -1;")?;
    writeln!(w, "end pseudo-Boolean proof;")?;
    Ok(())
}

fn emit_layer_reduction<W: Write>(
    inp: &PhpLayer,
    layer_idx: usize,
    mut cur: usize,
    w: &mut W,
) -> io::Result<(PhpLayer, usize)> {
    let n = inp.n_pigeons;
    let m = inp.n_holes;
    assert!(n > m, "layer reduction needs n > m; got n={} m={}", n, m);
    let new_n = n - 1;
    let new_m = m - 1;
    let p = |i, j| (inp.name)(i, j);
    let n_p = |i, j| format!("~{}", (inp.name)(i, j));
    let q_name = move |i: usize, j: usize| format!("Q{}_{}_{}", layer_idx, i, j);
    let q_name_box: Box<dyn Fn(usize, usize) -> String> =
        Box::new(move |i, j| format!("Q{}_{}_{}", layer_idx, i, j));

    writeln!(w, "% === Layer {}: reduce PHP-{}-{} → PHP-{}-{} ===",
             layer_idx, n, m, new_n, new_m)?;

    // Step 1: introduce Q vars via 4 reds each.
    let mut q_id: std::collections::HashMap<(usize, usize), usize> = Default::default();
    for i in 1..n {
        for j in 1..m {
            let q = q_name(i, j);
            let nq = format!("~{}", q);
            writeln!(w, "% Define {} = P_{{{},{}}} ∨ (P_{{{},{}}} ∧ P_{{{},{}}})",
                     q, i, j, i, m, n, j)?;
            writeln!(w, "red 1 {} 1 {} >= 1 : {} -> 1 ;", q, n_p(i, j), q)?;
            writeln!(w, "red 1 {} 1 {} 1 {} >= 1 : {} -> 1 ;",
                     q, n_p(i, m), n_p(n, j), q)?;
            writeln!(w, "red 1 {} 1 {} 1 {} >= 1 : {} -> 0 ;",
                     nq, p(i, j), p(i, m), q)?;
            writeln!(w, "red 1 {} 1 {} 1 {} >= 1 : {} -> 0 ;",
                     nq, p(i, j), p(n, j), q)?;
            q_id.insert((i, j), cur + 1);
            cur += 4;
        }
    }

    // Step 2: derive Q-pigeon clauses (3M pol steps per pigeon, see walkthrough).
    let mut new_pigeon = vec![0usize; new_n];
    let pigeon_n = inp.pigeon[n - 1];
    for i in 1..n {
        let pig_i = inp.pigeon[i - 1];
        let mut_i_n_m = *inp.mutex.get(&(i.min(n), i.max(n), m)).expect("mut(i, n, m)");
        writeln!(w, "% Q-pigeon clause for pigeon {} (layer {}).", i, layer_idx)?;
        // E = pigeon_i + mutex(i, n, m)
        writeln!(w, "pol {} {} + s ;", pig_i, mut_i_n_m)?;
        cur += 1;
        let mut prev = cur;
        // F = E + pigeon_n
        writeln!(w, "pol {} {} + s ;", prev, pigeon_n)?;
        cur += 1; prev = cur;
        // G_k = prev + C1_{i,k} for k=1..m-1
        for k in 1..m {
            let c1 = *q_id.get(&(i, k)).unwrap();
            writeln!(w, "pol {} {} + s ;", prev, c1)?;
            cur += 1; prev = cur;
        }
        // I_k = prev + C2_{i,k}
        for k in 1..m {
            let c2 = q_id[&(i, k)] + 1;
            writeln!(w, "pol {} {} + s ;", prev, c2)?;
            cur += 1; prev = cur;
        }
        // K = prev + pigeon_i
        writeln!(w, "pol {} {} + s ;", prev, pig_i)?;
        cur += 1; prev = cur;
        // L_k = prev + C1_{i,k}
        for k in 1..m {
            let c1 = q_id[&(i, k)];
            writeln!(w, "pol {} {} + s ;", prev, c1)?;
            cur += 1; prev = cur;
        }
        new_pigeon[i - 1] = prev;
    }

    // Step 3: Q-mutex clauses (7 pol per).  Case split on P_{n,k}.
    let mut new_mutex: std::collections::HashMap<(usize, usize, usize), usize> = Default::default();
    for k in 1..m {
        for i in 1..(n - 1) {
            for j in (i + 1)..n {
                let c3_i = q_id[&(i, k)] + 2;
                let c4_i = q_id[&(i, k)] + 3;
                let c3_j = q_id[&(j, k)] + 2;
                let c4_j = q_id[&(j, k)] + 3;
                let mut_ij_k = inp.mutex[&(i, j, k)];
                let mut_ij_m = inp.mutex[&(i, j, m)];
                let mut_in_k = *inp.mutex.get(&(i.min(n), i.max(n), k))
                    .or_else(|| inp.mutex.get(&(n.min(i), n.max(i), k))).unwrap();
                let mut_jn_k = *inp.mutex.get(&(j.min(n), j.max(n), k))
                    .or_else(|| inp.mutex.get(&(n.min(j), n.max(j), k))).unwrap();
                writeln!(w, "% Q-mutex ~Q_{{{},{}}} + ~Q_{{{},{}}} (7 pol).",
                         i, k, j, k)?;
                // Case 1 (2 pol)
                writeln!(w, "pol {} {} + s ;", c4_i, mut_ij_k)?; cur += 1; let r1 = cur;
                writeln!(w, "pol {} {} + s ;", r1, c4_j)?; cur += 1; let case1 = cur;
                // Case 2 (4 pol)
                writeln!(w, "pol {} {} + s ;", c3_i, mut_in_k)?; cur += 1; let sg = cur;
                writeln!(w, "pol {} {} + s ;", sg, mut_ij_m)?; cur += 1; let sp = cur;
                writeln!(w, "pol {} {} + s ;", sp, c3_j)?; cur += 1; let spp = cur;
                writeln!(w, "pol {} {} + s ;", spp, mut_jn_k)?; cur += 1; let case2 = cur;
                // Combine
                writeln!(w, "pol {} {} + s ;", case1, case2)?; cur += 1;
                new_mutex.insert((i, j, k), cur);
            }
        }
    }
    writeln!(w)?;

    let new_layer = PhpLayer {
        n_pigeons: new_n,
        n_holes: new_m,
        name: q_name_box,
        pigeon: new_pigeon,
        mutex: new_mutex,
    };
    Ok((new_layer, cur))
}

fn emit_closure<W: Write>(
    layer: &PhpLayer,
    mut cur: usize,
    w: &mut W,
) -> io::Result<usize> {
    let k = layer.n_pigeons;
    let m = layer.n_holes;
    if m == 2 && k >= 3 {
        // Cyclic-pigeon-swap red.  Cycle BOTH P-vars and Q-row vars.
        // (Only the current layer's vars need cycling since earlier
        // layers' P vars are no longer referenced.)
        writeln!(w, "% Closure: PHP-{}-{} via cyclic-pigeon red.", k, m)?;
        let mut sub = Vec::new();
        for src in 1..=k {
            let dst = if src == k { 1 } else { src + 1 };
            for h in 1..=m {
                sub.push(format!("{} -> {}", (layer.name)(src, h), (layer.name)(dst, h)));
            }
        }
        writeln!(w, "red 1 {} >= 1 : {} ;", (layer.name)(1, 1), sub.join(" "))?;
        cur += 1;
        Ok(cur)
    } else if m == 1 {
        writeln!(w, "% Closure: PHP-{}-1 (K pigeons in 1 hole) trivially UNSAT.", k)?;
        Ok(cur)
    } else {
        panic!("closure for PHP-{}-{} not implemented", k, m)
    }
}

// ─── RoundRobin emitter ────────────────────────────────────────────────────

fn emit_roundrobin<W: Write>(
    n: usize, d: usize, n_clauses: usize, w: &mut W,
) -> io::Result<()> {
    assert!(n >= 2 && d >= 1);
    let n_pairs = n * (n - 1) / 2;
    let capacity = d * n / 2;
    assert!(n_pairs > capacity, "RR n={} d={} not UNSAT", n, d);
    let var = |pair_idx: usize, day_idx: usize| -> usize {
        pair_idx * d + day_idx + 1
    };
    let pairs: Vec<(usize, usize)> = (0..n)
        .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
        .collect();

    // CNF clause IDs (we know the layout matches official benchmark).
    // Per-pair block: 1 pigeon + C(d,2) pair-day mutex.
    let pair_block = 1 + d * (d - 1) / 2;
    // pigeon_id(p) = 1 + p * pair_block  (1-indexed CNF clause ID).
    let pigeon_id = |p: usize| 1 + p * pair_block;
    // team_day_mutex base: after all n_pairs pair-blocks.
    let team_base = n_pairs * pair_block;
    // For (team t, day k), the C(K, 2) mutex clauses start at:
    //   team_base + (cumulative offset for prior (t, k))
    //   where each (t, k) has C(K, 2) clauses, K = n-1.
    let k_team = n - 1;  // matches per team
    let c_k_2 = k_team * (k_team - 1) / 2;
    let team_day_block = c_k_2;
    // team_day_mutex_id(t, k, pair_i, pair_j) requires the (pair_i, pair_j)
    // index within the (t, k) block.  Inside each (t, k), pairs are listed
    // as: for i in 0..K, for j in (i+1)..K → C(K,2) entries.
    let matches_of_team: Vec<Vec<usize>> = (0..n)
        .map(|t| {
            let mut m: Vec<usize> = (0..n_pairs)
                .filter(|&pi| { let (a, b) = pairs[pi]; a == t || b == t })
                .collect();
            m.sort();
            m
        })
        .collect();
    let team_day_mutex_id = |t: usize, k: usize, pi: usize, pj: usize| -> usize {
        let m = &matches_of_team[t];
        let i = m.iter().position(|&x| x == pi).expect("pi in team");
        let j = m.iter().position(|&x| x == pj).expect("pj in team");
        let (i, j) = if i < j { (i, j) } else { (j, i) };
        // Index within the (t, k) block:
        //   for ii in 0..K, for jj in (ii+1)..K → linearised
        // Linear pos of (i, j) = sum_{ii<i} (K - 1 - ii) + (j - i - 1)
        let mut pos = 0;
        for ii in 0..i { pos += k_team - 1 - ii; }
        pos += j - i - 1;
        // Total (t, k) offset within the team_day block:
        let block_offset = t * d * team_day_block + k * team_day_block;
        team_base + block_offset + pos + 1
    };

    writeln!(w, "pseudo-Boolean proof version 3.0")?;
    writeln!(w, "% RoundRobin n={} d={}: {} matches > {} slots.",
             n, d, n_pairs, capacity)?;
    writeln!(w, "f {};", n_clauses)?;
    writeln!(w)?;

    let mut cur = n_clauses;

    // Step 1: per (team, day) at-most-1 via recursive-red subroutine.
    let mut team_day_amo_id: std::collections::HashMap<(usize, usize), usize> = Default::default();
    writeln!(w, "% --- Step 1: per (team, day) at-most-1 ({} = n-1 matches per team) ---",
             k_team)?;
    if k_team < 2 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "n_teams < 3 has no team-day mutex; cannot apply Cook subroutine",
        ));
    }
    for t in 0..n {
        let mt = &matches_of_team[t];
        for k in 0..d {
            let mvars: Vec<String> = mt.iter().map(|&p| format!("x{}", var(p, k))).collect();
            if k_team == 2 {
                // IH(2) = the single binary mutex itself.
                let amo = team_day_mutex_id(t, k, mt[0], mt[1]);
                team_day_amo_id.insert((t, k), amo);
                continue;
            }
            // IH(3) base: pol of 3 mutex / 2.
            let m01 = team_day_mutex_id(t, k, mt[0], mt[1]);
            let m02 = team_day_mutex_id(t, k, mt[0], mt[2]);
            let m12 = team_day_mutex_id(t, k, mt[1], mt[2]);
            writeln!(w, "% IH(3) for team {} day {}: at-most-1 of {}, {}, {}.",
                     t, k, mvars[0], mvars[1], mvars[2])?;
            writeln!(w, "pol {} {} + {} + 2 d ;", m01, m02, m12)?;
            cur += 1;
            let mut current_ih = cur;
            // IH(k) for k = 4..=K via recursive red.
            for kk in 4..=k_team {
                let lits: Vec<String> = (0..kk)
                    .map(|i| format!("+1 ~{}", mvars[i])).collect();
                writeln!(w, "red {} >= {} : {} -> 0 ;",
                         lits.join(" "), kk - 1, mvars[kk - 1])?;
                cur += 1;
                current_ih = cur;
            }
            team_day_amo_id.insert((t, k), current_ih);
        }
    }
    writeln!(w)?;
    let _ = current_ih_stub();   // (silence "unused" if any path)

    // Step 2: per day at-most-n/2 = sum of n team-amo's / 2.
    let mut per_day_amo: Vec<usize> = vec![0; d];
    writeln!(w, "% --- Step 2: per day at-most-{} (= n/2 matches) ---", n / 2)?;
    for k in 0..d {
        let team_ids: Vec<usize> = (0..n).map(|t| team_day_amo_id[&(t, k)]).collect();
        let mut expr = team_ids[0].to_string();
        for tid in &team_ids[1..] { expr += &format!(" {} +", tid); }
        expr += " 2 d";
        writeln!(w, "pol {} ;", expr)?;
        cur += 1;
        per_day_amo[k] = cur;
    }
    writeln!(w)?;

    // Step 3: total at-most-(d * n/2) = sum per_day.
    writeln!(w, "% --- Step 3: sum per-day at-most → total at-most ---")?;
    let mut expr = per_day_amo[0].to_string();
    for k in 1..d { expr += &format!(" {} +", per_day_amo[k]); }
    writeln!(w, "pol {} ;", expr)?;
    cur += 1;
    let total_amo = cur;
    writeln!(w)?;

    // Step 4: pigeon-sum at-least-n_pairs.
    writeln!(w, "% --- Step 4: sum pigeon clauses → at-least-n_pairs ---")?;
    let mut expr = pigeon_id(0).to_string();
    for p in 1..n_pairs { expr += &format!(" {} +", pigeon_id(p)); }
    writeln!(w, "pol {} ;", expr)?;
    cur += 1;
    let pigeon_sum = cur;
    writeln!(w)?;

    // Step 5: contradiction.
    writeln!(w, "% --- Step 5: combine → contradiction ---")?;
    writeln!(w, "pol {} {} + ;", total_amo, pigeon_sum)?;
    cur += 1;
    writeln!(w, "rup >= 1 ;")?;
    writeln!(w)?;
    writeln!(w, "output NONE;")?;
    writeln!(w, "conclusion UNSAT : -1;")?;
    writeln!(w, "end pseudo-Boolean proof;")?;
    let _ = cur;
    Ok(())
}

// Helper that does nothing — placeholder so that an unused-variable
// path warning doesn't surface when `kk` loops zero times.
fn current_ih_stub() -> usize { 0 }

// ─── Embedded-pigeonhole emitter (generic cardinality + mutex) ──────────────
//
// Generalises PHP/RoundRobin to ANY CNF carrying an embedded pigeonhole,
// including reshuffled / polarity-flipped encodings (e.g. harder-fphp):
// P variable-disjoint at-least-one "pigeon" clauses of equal arity S, with
// literals of ANY polarity, where each "hole" (the P pigeon-literals for
// one slot) forms a COMPLETE pairwise-mutex clique (holds <= 1).  P > S =>
// UNSAT.  Holes are recovered two ways (tried in order):
//   (A) component: connected components of the cross-pigeon mutex graph
//                  (PHP / reshuffled fphp);
//   (B) aligned:   the s-th literal of each pigeon sorted by |var|
//                  (MVRoundRobin, whose team-capacity mutexes merge the
//                  component graph).
// The proof is emitted at the LITERAL level so flipped polarities work
// transparently.  Detected from raw clause structure (no hand-coded family
// knowledge).  Port of `tools/cook_card_proof.py`.

/// Extracted embedded-pigeonhole structure (see [`detect_embedded_pigeonhole`]).
/// Carries clause ids + signed slot literals because, unlike PHP/RoundRobin,
/// the variable layout is read out of the input CNF (and may be flipped).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmbeddedPigeonhole {
    /// 1-based CNF clause id of each pigeon's at-least-one clause.
    pub pigeon_ids: Vec<usize>,
    /// holes[s] = the P pigeon-LITERALS forming hole s (in pigeon order).
    pub holes: Vec<Vec<i32>>,
    /// 1-based clause id of the binary clause EXCLUDING the literal pair
    /// (la, lb) — i.e. the mutex `~la v ~lb`.  Keyed (min, max).
    pub mutex_ids: std::collections::HashMap<(i32, i32), usize>,
}

/// Try to recognise an embedded pigeonhole.  Pigeons = variable-disjoint
/// at-least-one clauses (ANY polarity) of arity >= 3, all sharing the
/// first such arity seen.  Holes are recovered by [`recover_component`]
/// (cross-pigeon mutex components) and, failing that, [`recover_aligned`]
/// (s-th literal of each pigeon).  Each hole must be a COMPLETE P-clique;
/// requires P > S.  Returns `None` if the structure is absent — so
/// emission only ever fires on a confirmed pigeonhole, with every
/// referenced mutex present (sound by construction).
pub fn detect_embedded_pigeonhole(
    clauses: &[Vec<i32>],
    _nvars: usize,
) -> Option<EmbeddedPigeonhole> {
    use std::collections::{HashMap, HashSet};
    // Pigeons: disjoint clauses of the first arity (>= 3) seen.
    let mut arity = 0usize;
    let mut pigeons: Vec<Vec<i32>> = Vec::new();
    let mut pigeon_ids: Vec<usize> = Vec::new();
    for (i, c) in clauses.iter().enumerate() {
        if c.len() >= 2 {
            if arity == 0 && c.len() >= 3 {
                arity = c.len();
            }
            if arity != 0 && c.len() == arity {
                pigeons.push(c.clone());
                pigeon_ids.push(i + 1);
            }
        }
    }
    let p = pigeons.len();
    let s = arity;
    if p < 3 || s < 2 || p <= s {
        return None;
    }
    // Variable-disjoint (by |var|) + literal -> pigeon map.
    let mut seen: HashSet<i32> = HashSet::new();
    let mut lit2pig: HashMap<i32, usize> = HashMap::new();
    for (pi, g) in pigeons.iter().enumerate() {
        for &l in g {
            if !seen.insert(l.abs()) {
                return None;
            }
            lit2pig.insert(l, pi);
        }
    }
    // Binary mutex index keyed on the EXCLUDED literal pair (~la v ~lb).
    let mut mutex_ids: HashMap<(i32, i32), usize> = HashMap::new();
    for (i, c) in clauses.iter().enumerate() {
        if c.len() == 2 {
            let la = -c[0];
            let lb = -c[1];
            let key = if la < lb { (la, lb) } else { (lb, la) };
            mutex_ids.entry(key).or_insert(i + 1);
        }
    }
    let holes = recover_component(&pigeons, &lit2pig, &mutex_ids)
        .or_else(|| recover_aligned(&pigeons, &mutex_ids))?;
    if holes.is_empty() || p <= holes.len() {
        return None;
    }
    Some(EmbeddedPigeonhole { pigeon_ids, holes, mutex_ids })
}

/// Holes = connected components of the cross-pigeon mutex graph; each must
/// be a complete P-clique with one literal per pigeon.  Seeds from pigeon
/// 0's literals (one per hole) for a deterministic hole order.  Handles
/// PHP and reshuffled/flipped fphp.
fn recover_component(
    pigeons: &[Vec<i32>],
    lit2pig: &std::collections::HashMap<i32, usize>,
    mutex_ids: &std::collections::HashMap<(i32, i32), usize>,
) -> Option<Vec<Vec<i32>>> {
    use std::collections::{HashMap, HashSet};
    let p = pigeons.len();
    let mut adj: HashMap<i32, HashSet<i32>> = HashMap::new();
    for &(la, lb) in mutex_ids.keys() {
        if let (Some(&pa), Some(&pb)) = (lit2pig.get(&la), lit2pig.get(&lb))
            && pa != pb {
                adj.entry(la).or_default().insert(lb);
                adj.entry(lb).or_default().insert(la);
            }
    }
    let mut seen: HashSet<i32> = HashSet::new();
    let mut holes: Vec<Vec<i32>> = Vec::new();
    for &seed in &pigeons[0] {
        if seen.contains(&seed) {
            continue;
        }
        let mut stack = vec![seed];
        let mut comp: Vec<i32> = Vec::new();
        while let Some(u) = stack.pop() {
            if !seen.insert(u) {
                continue;
            }
            comp.push(u);
            if let Some(ns) = adj.get(&u) {
                for &v in ns {
                    if !seen.contains(&v) {
                        stack.push(v);
                    }
                }
            }
        }
        if comp.len() != p {
            return None;
        }
        let pigset: HashSet<usize> = comp.iter().map(|l| lit2pig[l]).collect();
        if pigset.len() != p {
            return None;
        }
        for i in 0..comp.len() {
            for j in (i + 1)..comp.len() {
                if !adj.get(&comp[i]).is_some_and(|ns| ns.contains(&comp[j])) {
                    return None;
                }
            }
        }
        comp.sort_by_key(|l| lit2pig[l]);
        holes.push(comp);
    }
    // Every pigeon literal must be covered by some hole.
    if seen.len() != p * pigeons[0].len() {
        return None;
    }
    Some(holes)
}

/// Holes = the s-th literal of each pigeon (sorted by |var|); each slot
/// must be a complete pairwise-mutex clique.  Handles MVRoundRobin (whose
/// team-capacity mutexes merge the component graph, so it needs this
/// positional method instead).
fn recover_aligned(
    pigeons: &[Vec<i32>],
    mutex_ids: &std::collections::HashMap<(i32, i32), usize>,
) -> Option<Vec<Vec<i32>>> {
    let p = pigeons.len();
    let s = pigeons[0].len();
    let pigs: Vec<Vec<i32>> = pigeons
        .iter()
        .map(|g| {
            let mut v = g.clone();
            v.sort_by_key(|l| l.abs());
            v
        })
        .collect();
    let mut holes: Vec<Vec<i32>> = Vec::with_capacity(s);
    for slot in 0..s {
        let hv: Vec<i32> = (0..p).map(|pp| pigs[pp][slot]).collect();
        for i in 0..p {
            for j in (i + 1)..p {
                let key = if hv[i] < hv[j] { (hv[i], hv[j]) } else { (hv[j], hv[i]) };
                if !mutex_ids.contains_key(&key) {
                    return None;
                }
            }
        }
        holes.push(hv);
    }
    Some(holes)
}

/// VeriPB term for `~l` (the literal being false): `~x{v}` if l>0 else `x{v}`.
fn neg_lit(l: i32) -> String {
    if l > 0 { format!("~x{}", l) } else { format!("x{}", -l) }
}

/// Emit the Cook cardinality proof for an embedded pigeonhole, at the
/// LITERAL level (so polarity-flipped encodings work transparently).  Per
/// hole, derive at-most-1 over its P literals via the recursive Cook
/// subroutine (base IH(3) = `pol` of 3 mutexes / 2; IH(k) = `red` on the
/// witness var -> {0,1}), sum the S holes (Sum ~l >= S*(P-1)) against the
/// P pigeon clauses (Sum l >= P), and combine: l + ~l = P*S over all P*S
/// literals, so P*S >= S*(P-1) + P = P*S + (P-S) forces 0 >= P-S -> ⊥.
fn emit_embedded_pigeonhole<W: Write>(
    ep: &EmbeddedPigeonhole,
    n_clauses: usize,
    w: &mut W,
) -> io::Result<()> {
    let p = ep.pigeon_ids.len();
    let s = ep.holes.len();
    assert!(p > s && p >= 3, "embedded pigeonhole needs P > S, P >= 3");
    let key = |a: i32, b: i32| if a < b { (a, b) } else { (b, a) };

    writeln!(w, "pseudo-Boolean proof version 3.0")?;
    writeln!(w, "% embedded pigeonhole: {} pigeons > {} holes (literal-level Cook)", p, s)?;
    writeln!(w, "f {};", n_clauses)?;
    writeln!(w)?;
    let mut cur = n_clauses;

    // Step 1: per-hole at-most-1 over the P pigeon-literals.
    writeln!(w, "% --- Step 1: per-hole at-most-1 over {} literals (recursive Cook) ---", p)?;
    let mut hole_amo: Vec<usize> = Vec::with_capacity(s);
    for hv in &ep.holes {
        let m01 = ep.mutex_ids[&key(hv[0], hv[1])];
        let m02 = ep.mutex_ids[&key(hv[0], hv[2])];
        let m12 = ep.mutex_ids[&key(hv[1], hv[2])];
        writeln!(w, "pol {} {} + {} + 2 d ;", m01, m02, m12)?;
        cur += 1;
        let mut current = cur;
        for k in 4..=p {
            let lits: Vec<String> =
                (0..k).map(|i| format!("+1 {}", neg_lit(hv[i]))).collect();
            let wl = hv[k - 1];
            writeln!(w, "red {} >= {} : x{} -> {} ;",
                     lits.join(" "), k - 1, wl.abs(), if wl > 0 { 0 } else { 1 })?;
            cur += 1;
            current = cur;
        }
        hole_amo.push(current);
    }
    writeln!(w)?;

    // Step 2: sum the S hole at-most-1's -> Sum ~x >= S*(P-1).
    writeln!(w, "% --- Step 2: sum hole at-most-1's ---")?;
    let mut expr = hole_amo[0].to_string();
    for h in &hole_amo[1..] {
        expr += &format!(" {} +", h);
    }
    writeln!(w, "pol {} ;", expr)?;
    cur += 1;
    let amo_sum = cur;
    writeln!(w)?;

    // Step 3: sum the P pigeon at-least-one clauses -> Sum x >= P.
    writeln!(w, "% --- Step 3: sum pigeon at-least-one clauses ---")?;
    let mut expr = ep.pigeon_ids[0].to_string();
    for &pid in &ep.pigeon_ids[1..] {
        expr += &format!(" {} +", pid);
    }
    writeln!(w, "pol {} ;", expr)?;
    cur += 1;
    let pigeon_sum = cur;
    writeln!(w)?;

    // Step 4: combine -> contradiction.
    writeln!(w, "% --- Step 4: combine -> contradiction ---")?;
    writeln!(w, "pol {} {} + ;", amo_sum, pigeon_sum)?;
    cur += 1;
    writeln!(w, "rup >= 1 ;")?;
    writeln!(w)?;
    writeln!(w, "output NONE;")?;
    writeln!(w, "conclusion UNSAT : -1;")?;
    writeln!(w, "end pseudo-Boolean proof;")?;
    let _ = cur;
    Ok(())
}

// ─── Clique-coloring emitter (two-level composed cardinality) ───────────────
//
// A clique-coloring formula asserts a graph contains a K-clique (via K
// selector "clique-slots") yet is C-colorable, with K > C — UNSAT because
// the K mutually-adjacent clique vertices need K distinct colors.  The
// pigeonhole lives at the COMPOSED clique-slot → color level, so the proof
// composes the two cardinality layers (clique membership × coloring):
//
//   z_{i,v,c} = clique_{i,v} AND col_{v,c}      (AND reification, red)
//   y_{i,c}   = OR_v z_{i,v,c}                   (OR  reification, red)
//   (A) OR_c y_{i,c}  per slot                   (composed at-least-one)
//   (B) ~y_{i,c} | ~y_{j,c}  per color, i<j      (composed at-most-1)
//   PHP-K-C on y                                 -> contradiction
//
// (A)/(B) are derived with `rup` plus intermediate lemmas that make unit
// propagation cascade through the existential composition (the `OR_v z`
// disjunction doesn't unit-propagate on its own): T,U for (A); N,Q for (B).
// Port of `tools/cook_cliquecoloring_proof.py`.

/// Extracted clique-coloring structure (see [`detect_clique_coloring`]).
/// `clique[i][v]` is the var "clique-slot i is at vertex v" and
/// `color[v][c]` the var "vertex v has color c", aligned so index `v`
/// means the same vertex in both.  `nvars` is the max formula var (the
/// fresh z/y vars are allocated above it).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliqueColoring {
    pub clique: Vec<Vec<i32>>,
    pub color: Vec<Vec<i32>>,
    pub nvars: usize,
}

/// Recognise a clique-coloring CNF: the K largest-arity all-positive
/// clauses are clique-membership (arity = #vertices N), the next N
/// all-positive clauses are vertex-color (arity = #colors C), with K > C
/// and K >= 3, C >= 2.  Vertices are aligned by ordering color-clauses by
/// their min var (matches the clique-clauses' v-th sorted var).  Returns
/// `None` if the shape is absent — emission only fires on a match, and the
/// `rup` steps re-derive every lemma against the DB, so a spurious match
/// simply fails verification rather than producing an unsound proof.
pub fn detect_clique_coloring(clauses: &[Vec<i32>], nvars: usize) -> Option<CliqueColoring> {
    use std::collections::HashMap;
    let mut by_arity: HashMap<usize, Vec<Vec<i32>>> = HashMap::new();
    for c in clauses {
        if c.len() >= 2 && c.iter().all(|&l| l > 0) {
            let mut s = c.clone();
            s.sort_unstable();
            by_arity.entry(c.len()).or_default().push(s);
        }
    }
    if by_arity.len() < 2 {
        return None;
    }
    let mut arities: Vec<usize> = by_arity.keys().copied().collect();
    arities.sort_unstable();
    let n_arity = arities[arities.len() - 1]; // clique arity = #vertices N
    let c_arity = arities[arities.len() - 2]; // color arity  = #colors C
    let clique = by_arity[&n_arity].clone();
    let mut color = by_arity[&c_arity].clone();
    let (k, n, c) = (clique.len(), n_arity, c_arity);
    // K > C (the UNSAT pigeonhole), K <= N (a clique can't have more slots
    // than vertices — rejects coincidental arity matches such as the
    // profitable-robust-production family, where K=78 > N=40), K >= 3 and
    // C >= 2 (recursive at-most-1 base + >= 2 colors), and the color-clause
    // count must equal the vertex count N.
    if color.len() != n || k <= c || k > n || k < 3 || c < 2 {
        return None;
    }
    // Both cardinality layers must be variable-disjoint (K slots × N
    // vertices and N × C colors, sharing no variables) — the hallmark of a
    // genuine clique-coloring encoding.  A non-clique-coloring that merely
    // matches the arity profile generally reuses variables and is rejected
    // here, so the emitted proof's `rup` lemmas reference clauses that
    // actually exist (sound by construction, not just caught by VeriPB).
    {
        use std::collections::HashSet;
        let mut seen: HashSet<i32> = HashSet::new();
        for clause in clique.iter().chain(color.iter()) {
            for &v in clause {
                if !seen.insert(v) {
                    return None;
                }
            }
        }
    }
    color.sort_by_key(|cl| cl[0]); // order vertices by ascending min var
    // The refutation's composed at-most-1 step (N) derives, for every colour
    // j, slot pair i < i' and vertex pair (v, w), that slot i holding v with
    // colour j and slot i' holding w with colour j contradict.  Check that
    // the formula carries what that rup step consumes: for v = w the mutex
    // ~clique_{i,v} v ~clique_{i',v}; for v != w either the colour mutex
    // ~col_{v,j} v ~col_{w,j} or the edge-variable route of the standard
    // encoding — (e v ~clique_{i,v} v ~clique_{i',w}) and (~e v ~col_{v,j}
    // v ~col_{w,j}).  A formula carrying only the at-least-one layers is
    // satisfiable (a unit-propagated multiplier residual matched the arity
    // profile and the disjointness test, 2026-09-15).
    {
        use std::collections::{HashMap, HashSet};
        let mut mutex: HashSet<(i32, i32)> = HashSet::new();
        let mut tern: HashMap<(i32, i32), Vec<i32>> = HashMap::new();
        for cl in clauses {
            match cl.len() {
                2 if cl[0] < 0 && cl[1] < 0 => { mutex.insert(((-cl[0]).min(-cl[1]), (-cl[0]).max(-cl[1]))); }
                3 => {
                    let negs: Vec<i32> = cl.iter().filter(|&&l| l < 0).map(|&l| -l).collect();
                    if negs.len() == 2 {
                        // (e v ~a v ~b): index the pair, remember e
                        let e = *cl.iter().find(|&&l| l > 0).unwrap();
                        tern.entry((negs[0].min(negs[1]), negs[0].max(negs[1]))).or_default().push(e);
                    } else if negs.len() == 3 {
                        // (~e v ~col v ~col): index on each pair, third = the remaining negative literal
                        for t in 0..3 {
                            let (a, b) = (negs[(t + 1) % 3], negs[(t + 2) % 3]);
                            tern.entry((a.min(b), a.max(b))).or_default().push(-negs[t]);
                        }
                    }
                }
                _ => {}
            }
        }
        let has = |a: i32, b: i32| mutex.contains(&(a.min(b), a.max(b)));
        let third = |a: i32, b: i32| -> &[i32] { tern.get(&(a.min(b), a.max(b))).map(|v| v.as_slice()).unwrap_or(&[]) };
        for j in 0..c {
            for i in 0..k { for ii in (i + 1)..k { for v in 0..n { for w in 0..n {
                if v == w {
                    if !has(clique[i][v], clique[ii][v]) { return None; }
                } else if !has(color[v][j], color[w][j]) {
                    let route = third(clique[i][v], clique[ii][w]).iter()
                        .any(|&e| third(color[v][j], color[w][j]).contains(&-e));
                    if !route { return None; }
                }
            } } } }
        }
    }
    Some(CliqueColoring { clique, color, nvars })
}

/// Emit the two-level composed-PHP proof for a clique-coloring instance.
fn emit_clique_coloring<W: Write>(
    cc: &CliqueColoring,
    n_clauses: usize,
    w: &mut W,
) -> io::Result<()> {
    use std::collections::HashMap;
    let k = cc.clique.len();
    let n = cc.clique[0].len();
    let c = cc.color[0].len();
    assert!(k > c && k >= 3 && c >= 2, "clique-coloring needs K > C, K >= 3");
    let cl = |i: usize, v: usize| cc.clique[i][v]; // clique_{i,v}
    let co = |v: usize, j: usize| cc.color[v][j]; // col_{v,c}
    // Fresh extension vars above the formula's max var.
    let base = cc.nvars as i32;
    let zid = |i: usize, v: usize, j: usize| base + 1 + (i * n * c + v * c + j) as i32;
    let yid = |i: usize, j: usize| base + (k * n * c) as i32 + 1 + (i * c + j) as i32;

    writeln!(w, "pseudo-Boolean proof version 3.0")?;
    writeln!(w, "% clique-coloring two-level: composed PHP-{}-{} (slot->color)", k, c)?;
    writeln!(w, "f {};", n_clauses)?;
    writeln!(w)?;
    let mut cur = n_clauses;

    // z = clique AND col
    for i in 0..k {
        for v in 0..n {
            for j in 0..c {
                let z = zid(i, v, j);
                writeln!(w, "red 1 ~x{} 1 x{} >= 1 : x{} -> 0 ;", z, cl(i, v), z)?;
                writeln!(w, "red 1 ~x{} 1 x{} >= 1 : x{} -> 0 ;", z, co(v, j), z)?;
                writeln!(w, "red 1 x{} 1 ~x{} 1 ~x{} >= 1 : x{} -> 1 ;", z, cl(i, v), co(v, j), z)?;
                cur += 3;
            }
        }
    }
    // y = OR_v z
    for i in 0..k {
        for j in 0..c {
            let y = yid(i, j);
            for v in 0..n {
                writeln!(w, "red 1 ~x{} 1 x{} >= 1 : x{} -> 1 ;", zid(i, v, j), y, y)?;
                cur += 1;
            }
            let terms: String = (0..n).map(|v| format!("1 x{}", zid(i, v, j))).collect::<Vec<_>>().join(" ");
            writeln!(w, "red 1 ~x{} {} >= 1 : x{} -> 0 ;", y, terms, y)?;
            cur += 1;
        }
    }
    // (A) composed at-least-one, via rup intermediates that cascade UP
    let mut a_id = vec![0usize; k];
    for i in 0..k {
        for v in 0..n {
            for j in 0..c {
                writeln!(w, "rup 1 ~x{} 1 ~x{} 1 x{} >= 1 ;", cl(i, v), co(v, j), yid(i, j))?; // T
                cur += 1;
            }
        }
        for v in 0..n {
            let terms: String = (0..c).map(|j| format!("1 x{}", yid(i, j))).collect::<Vec<_>>().join(" ");
            writeln!(w, "rup 1 ~x{} {} >= 1 ;", cl(i, v), terms)?; // U
            cur += 1;
        }
        let terms: String = (0..c).map(|j| format!("1 x{}", yid(i, j))).collect::<Vec<_>>().join(" ");
        writeln!(w, "rup {} >= 1 ;", terms)?; // (A)
        cur += 1;
        a_id[i] = cur;
    }
    // (B) composed at-most-1, via rup intermediates
    let mut b_id: HashMap<(usize, usize, usize), usize> = HashMap::new();
    for j in 0..c {
        for i in 0..k {
            for jj in (i + 1)..k {
                for v in 0..n {
                    for ww in 0..n {
                        writeln!(w, "rup 1 ~x{} 1 ~x{} >= 1 ;", zid(i, v, j), zid(jj, ww, j))?; // N
                        cur += 1;
                    }
                }
                for v in 0..n {
                    writeln!(w, "rup 1 ~x{} 1 ~x{} >= 1 ;", zid(i, v, j), yid(jj, j))?; // Q
                    cur += 1;
                }
                writeln!(w, "rup 1 ~x{} 1 ~x{} >= 1 ;", yid(i, j), yid(jj, j))?; // (B)
                cur += 1;
                b_id.insert((i, jj, j), cur);
            }
        }
    }
    // PHP-K-C on y: per-color at-most-1 (recursive Cook) + sum + contradiction
    let mut hole_amo = vec![0usize; c];
    for j in 0..c {
        let ys: Vec<i32> = (0..k).map(|i| yid(i, j)).collect();
        writeln!(w, "pol {} {} + {} + 2 d ;", b_id[&(0, 1, j)], b_id[&(0, 2, j)], b_id[&(1, 2, j)])?;
        cur += 1;
        let mut cid = cur;
        for kk in 4..=k {
            let lits: String = (0..kk).map(|t| format!("1 ~x{}", ys[t])).collect::<Vec<_>>().join(" ");
            writeln!(w, "red {} >= {} : x{} -> 0 ;", lits, kk - 1, ys[kk - 1])?;
            cur += 1;
            cid = cur;
        }
        hole_amo[j] = cid;
    }
    let mut expr = hole_amo[0].to_string();
    for &h in &hole_amo[1..] {
        expr += &format!(" {} +", h);
    }
    writeln!(w, "pol {} ;", expr)?;
    cur += 1;
    let amo_sum = cur;
    let mut expr = a_id[0].to_string();
    for i in 1..k {
        expr += &format!(" {} +", a_id[i]);
    }
    writeln!(w, "pol {} ;", expr)?;
    cur += 1;
    let pig_sum = cur;
    writeln!(w, "pol {} {} + ;", amo_sum, pig_sum)?;
    cur += 1;
    writeln!(w, "rup >= 1 ;")?;
    writeln!(w, "output NONE;")?;
    writeln!(w, "conclusion UNSAT : -1;")?;
    writeln!(w, "end pseudo-Boolean proof;")?;
    let _ = cur;
    Ok(())
}

// ─── Mutilated chessboard / bipartite matching emitter ──────────────────────
//
// A perfect-matching (domino-tiling) encoding: each square v has an
// at-least-one over its incident edge vars plus pairwise mutexes
// (at-most-one) — exactly-one edge per square.  The square-adjacency graph
// is bipartite; when the two sides differ in size (W > B) no perfect
// matching exists (mutilated chessboard: two removed same-colour corners
// leave 143 vs 144 squares).  Resolution-exponential (Alekhnovich 2004), but
// a one-shot cutting-planes argument:
//   sum minority at-most-1  -> sum_e ~e >= E - B
//   sum majority at-least-1 -> sum_e  e >= W            (+ forced-off edges)
// each edge is one majority + one minority endpoint, so e + ~e cancel to E;
// the forced-off edges left over are killed by their negative units, leaving
// W - B <= 0 -> contradiction.  Port of `tools/cook_mutilated_proof.py`.

/// Extracted bipartite perfect-matching structure (see
/// [`detect_mutilated_chessboard`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutilatedChessboard {
    /// Each minority-side square's incident (non-forced) edge vars.
    pub min_edges: Vec<Vec<i32>>,
    /// 1-based clause ids of the majority-side at-least-one clauses.
    pub maj_ids: Vec<usize>,
    /// 1-based clause id of each binary mutex `~a v ~b`, keyed (min, max).
    pub mutex_ids: std::collections::HashMap<(i32, i32), usize>,
    /// 1-based clause ids of the negative units `~e` (forced-off edges).
    pub unit_ids: Vec<usize>,
    /// Majority / minority side sizes (w > b).
    pub w: usize,
    pub b: usize,
}

/// Recognise a bipartite perfect-matching infeasibility (mutilated
/// chessboard).  Square clauses = all-positive arity-`>=2` at-least-ones;
/// each non-forced edge var occurs in exactly two squares (its endpoints);
/// the square-adjacency graph must be bipartite with unequal sides; per
/// square the incident edges are pairwise-mutex.  Returns `None` unless every
/// referenced mutex is present, so emission only fires on a confirmed
/// structure (sound by construction).
pub fn detect_mutilated_chessboard(
    clauses: &[Vec<i32>],
    _nvars: usize,
) -> Option<MutilatedChessboard> {
    use std::collections::{HashMap, HashSet, VecDeque};
    let mut squares: Vec<Vec<i32>> = Vec::new();
    let mut sq_id: Vec<usize> = Vec::new();
    let mut forced: HashSet<i32> = HashSet::new();
    let mut unit_ids: Vec<usize> = Vec::new();
    let mut mutex_ids: HashMap<(i32, i32), usize> = HashMap::new();
    for (i, c) in clauses.iter().enumerate() {
        let cid = i + 1;
        if c.len() == 1 && c[0] < 0 {
            forced.insert(-c[0]);
            unit_ids.push(cid);
        } else if c.len() >= 2 && c.iter().all(|&x| x > 0) {
            let mut s = c.clone();
            s.sort_unstable();
            squares.push(s);
            sq_id.push(cid);
        } else if c.len() == 2 && c.iter().all(|&x| x < 0) {
            let (a, b) = (-c[0], -c[1]);
            mutex_ids.insert((a.min(b), a.max(b)), cid);
        }
    }
    if squares.len() < 4 {
        return None;
    }
    // edge -> the square indices it occurs in
    let mut occ: HashMap<i32, Vec<usize>> = HashMap::new();
    for (si, c) in squares.iter().enumerate() {
        for &v in c {
            occ.entry(v).or_default().push(si);
        }
    }
    // adjacency over non-forced edges (each must join exactly two squares)
    let n = squares.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (&v, sqs) in &occ {
        if forced.contains(&v) {
            continue;
        }
        if sqs.len() != 2 {
            return None;
        }
        adj[sqs[0]].push(sqs[1]);
        adj[sqs[1]].push(sqs[0]);
    }
    // 2-colour the square graph (BFS); reject if not bipartite
    let mut color = vec![-1i8; n];
    for start in 0..n {
        if color[start] != -1 {
            continue;
        }
        color[start] = 0;
        let mut q: VecDeque<usize> = VecDeque::new();
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            let cu = color[u];
            for &nb in &adj[u] {
                if color[nb] == -1 {
                    color[nb] = cu ^ 1;
                    q.push_back(nb);
                } else if color[nb] == cu {
                    return None;
                }
            }
        }
    }
    let side0: Vec<usize> = (0..n).filter(|&s| color[s] == 0).collect();
    let side1: Vec<usize> = (0..n).filter(|&s| color[s] != 0).collect();
    if side0.len() == side1.len() {
        return None; // balanced: no imbalance refutation
    }
    let (maj, mino) = if side0.len() > side1.len() {
        (&side0, &side1)
    } else {
        (&side1, &side0)
    };
    // every minority square's (non-forced) incident edges must be pairwise mutex
    let key = |a: i32, b: i32| if a < b { (a, b) } else { (b, a) };
    let mut min_edges: Vec<Vec<i32>> = Vec::with_capacity(mino.len());
    for &s in mino {
        let edges: Vec<i32> =
            squares[s].iter().copied().filter(|e| !forced.contains(e)).collect();
        for i in 0..edges.len() {
            for j in (i + 1)..edges.len() {
                if !mutex_ids.contains_key(&key(edges[i], edges[j])) {
                    return None;
                }
            }
        }
        min_edges.push(edges);
    }
    if min_edges.iter().all(|e| e.len() < 2) {
        return None;
    }
    let maj_ids: Vec<usize> = maj.iter().map(|&s| sq_id[s]).collect();
    Some(MutilatedChessboard {
        min_edges,
        maj_ids,
        mutex_ids,
        unit_ids,
        w: maj.len(),
        b: mino.len(),
    })
}

/// Emit the two-sided cardinality proof for a mutilated chessboard.
fn emit_mutilated_chessboard<W: Write>(
    mc: &MutilatedChessboard,
    n_clauses: usize,
    w: &mut W,
) -> io::Result<()> {
    let key = |a: i32, b: i32| if a < b { (a, b) } else { (b, a) };
    writeln!(w, "pseudo-Boolean proof version 3.0")?;
    writeln!(w, "% mutilated chessboard / bipartite matching: {} > {} (imbalance {})",
             mc.w, mc.b, mc.w - mc.b)?;
    writeln!(w, "f {};", n_clauses)?;
    writeln!(w)?;
    let mut cur = n_clauses;

    // Step 1: per-minority-square at-most-1 over its active edges.
    writeln!(w, "% --- per-minority-square at-most-1 (recursive Cook) ---")?;
    let mut amo_ids: Vec<usize> = Vec::with_capacity(mc.min_edges.len());
    for edges in &mc.min_edges {
        let k = edges.len();
        if k < 2 {
            continue;
        }
        if k == 2 {
            amo_ids.push(mc.mutex_ids[&key(edges[0], edges[1])]);
            continue;
        }
        let m01 = mc.mutex_ids[&key(edges[0], edges[1])];
        let m02 = mc.mutex_ids[&key(edges[0], edges[2])];
        let m12 = mc.mutex_ids[&key(edges[1], edges[2])];
        writeln!(w, "pol {} {} + {} + 2 d ;", m01, m02, m12)?;
        cur += 1;
        let mut current = cur;
        for j in 4..=k {
            let lits: Vec<String> =
                (0..j).map(|i| format!("+1 {}", neg_lit(edges[i]))).collect();
            let wl = edges[j - 1];
            writeln!(w, "red {} >= {} : x{} -> {} ;",
                     lits.join(" "), j - 1, wl.abs(), if wl > 0 { 0 } else { 1 })?;
            cur += 1;
            current = cur;
        }
        amo_ids.push(current);
    }
    writeln!(w)?;

    // Step 2: sum the minority at-most-1's  -> sum ~e >= E - B.
    writeln!(w, "% --- sum minority at-most-1's ---")?;
    let mut expr = amo_ids[0].to_string();
    for a in &amo_ids[1..] {
        expr += &format!(" {} +", a);
    }
    writeln!(w, "pol {} ;", expr)?;
    cur += 1;
    let min_sum = cur;
    writeln!(w)?;

    // Step 3: sum the majority at-least-one clauses  -> sum e >= W.
    writeln!(w, "% --- sum majority at-least-1 clauses ---")?;
    let mut expr = mc.maj_ids[0].to_string();
    for a in &mc.maj_ids[1..] {
        expr += &format!(" {} +", a);
    }
    writeln!(w, "pol {} ;", expr)?;
    cur += 1;
    let maj_sum = cur;
    writeln!(w)?;

    // Step 4: combine (edges cancel) + kill forced edges with their units.
    writeln!(w, "% --- combine -> W - B <= 0 contradiction ---")?;
    let mut comb = format!("{} {} +", maj_sum, min_sum);
    for &uid in &mc.unit_ids {
        comb += &format!(" {} +", uid);
    }
    writeln!(w, "pol {} ;", comb)?;
    cur += 1;
    writeln!(w, "rup >= 1 ;")?;
    writeln!(w)?;
    writeln!(w, "output NONE;")?;
    writeln!(w, "conclusion UNSAT : -1;")?;
    writeln!(w, "end pseudo-Boolean proof;")?;
    let _ = cur;
    Ok(())
}

// ─── Tests ──────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn php_cnf(n: usize, m: usize) -> Vec<Vec<i32>> {
        let var = |i: usize, j: usize| -> i32 { ((i - 1) * m + j) as i32 };
        let mut cs = Vec::new();
        for i in 1..=n {
            cs.push((1..=m).map(|j| var(i, j)).collect());
        }
        for k in 1..=m {
            for i in 1..=n {
                for j in (i + 1)..=n {
                    cs.push(vec![-var(i, k), -var(j, k)]);
                }
            }
        }
        cs
    }

    fn rr_cnf(n: usize, d: usize) -> Vec<Vec<i32>> {
        let pairs: Vec<(usize, usize)> = (0..n)
            .flat_map(|i| ((i + 1)..n).map(move |j| (i, j))).collect();
        let n_pairs = pairs.len();
        let var = |p: usize, k: usize| -> i32 { (p * d + k + 1) as i32 };
        let mut cs = Vec::new();
        for p in 0..n_pairs {
            cs.push((0..d).map(|k| var(p, k)).collect());
            for k1 in 0..d {
                for k2 in (k1 + 1)..d {
                    cs.push(vec![-var(p, k1), -var(p, k2)]);
                }
            }
        }
        for t in 0..n {
            let mut m: Vec<usize> = (0..n_pairs)
                .filter(|&pi| { let (a, b) = pairs[pi]; a == t || b == t })
                .collect();
            m.sort();
            for k in 0..d {
                for i in 0..m.len() {
                    for j in (i + 1)..m.len() {
                        cs.push(vec![-var(m[i], k), -var(m[j], k)]);
                    }
                }
            }
        }
        cs
    }

    #[test]
    fn detect_php_4_3() {
        let cnf = php_cnf(4, 3);
        let nv = 4 * 3;
        assert_eq!(detect_shape(&cnf, nv), CnfShape::Php { n: 4, m: 3 });
    }

    #[test]
    fn detect_php_20_19() {
        let cnf = php_cnf(20, 19);
        let nv = 20 * 19;
        assert_eq!(detect_shape(&cnf, nv), CnfShape::Php { n: 20, m: 19 });
    }

    #[test]
    fn detect_rr_n16_d13() {
        let cnf = rr_cnf(16, 13);
        let nv = 16 * 15 / 2 * 13;
        assert_eq!(detect_shape(&cnf, nv), CnfShape::RoundRobin { n_teams: 16, n_days: 13 });
    }

    #[test]
    fn exactly_one_csp_detects_php_and_rr() {
        // PHP and RoundRobin are exactly-one CSPs: disjoint at-least-one
        // pigeon clauses + binary at-most-one mutexes.
        assert!(is_exactly_one_csp(&php_cnf(4, 3)));
        assert!(is_exactly_one_csp(&rr_cnf(8, 5)));
    }

    #[test]
    fn exactly_one_csp_rejects_arithmetic_and_overlap() {
        // Mixed-polarity XOR clauses (no all-positive at-least-one) —
        // must keep the VSIDS portfolio, not route to EffectiveCount.
        let xor = vec![
            vec![1, 2, -3], vec![1, -2, 3], vec![-1, 2, 3], vec![-1, -2, -3],
            vec![4, 5, -6], vec![4, -5, 6], vec![-4, 5, 6], vec![-4, -5, -6],
        ];
        assert!(!is_exactly_one_csp(&xor));
        // At-least-one clauses that share a variable aren't a partition.
        let overlap = vec![vec![1, 2, 3], vec![3, 4, 5], vec![-1, -2]];
        assert!(!is_exactly_one_csp(&overlap));
    }

    #[test]
    fn detect_unknown_random() {
        let cnf = vec![vec![1, 2, 3], vec![-1, -2], vec![3, -4]];
        assert_eq!(detect_shape(&cnf, 4), CnfShape::Unknown);
    }

    #[test]
    fn emit_php_4_3_produces_output() {
        let cnf = php_cnf(4, 3);
        let shape = detect_shape(&cnf, 12);
        let mut buf = Vec::new();
        emit_proof(&shape, cnf.len(), &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        assert!(s.starts_with("pseudo-Boolean proof version 3.0"));
        assert!(s.contains("end pseudo-Boolean proof;"));
        // Sanity: should have at least n*M Q-defn reds (4 per Q).
        let n_red = s.lines().filter(|l| l.starts_with("red ")).count();
        assert!(n_red >= 24);   // 3*2 Q vars * 4 reds = 24
    }

    #[test]
    fn emit_rr_n4_d2_produces_output() {
        let cnf = rr_cnf(4, 2);
        let nv = 4 * 3 / 2 * 2;
        let shape = detect_shape(&cnf, nv);
        let mut buf = Vec::new();
        emit_proof(&shape, cnf.len(), &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        assert!(s.contains("RoundRobin n=4 d=2"));
        assert!(s.ends_with("end pseudo-Boolean proof;\n"));
    }

    /// PHP-P-S with NON-canonical variable numbering (stride 10) — so the
    /// byte-exact `detect_php` misses it and the generic embedded-
    /// pigeonhole detector must catch it instead.  pigeon i, slot j -> var
    /// `i*10 + j + 1`; per-slot complete mutex cliques.
    fn embedded_php_cnf(p: usize, s: usize) -> Vec<Vec<i32>> {
        let var = |i: usize, j: usize| (i * 10 + j + 1) as i32;
        let mut cs = Vec::new();
        for i in 0..p {
            cs.push((0..s).map(|j| var(i, j)).collect());
        }
        for j in 0..s {
            for i1 in 0..p {
                for i2 in (i1 + 1)..p {
                    cs.push(vec![-var(i1, j), -var(i2, j)]);
                }
            }
        }
        cs
    }

    #[test]
    fn detect_embedded_pigeonhole_non_canonical() {
        let cnf = embedded_php_cnf(4, 3); // 4 pigeons > 3 holes
        let shape = detect_shape(&cnf, 3 * 10 + 3);
        match &shape {
            CnfShape::EmbeddedPigeonhole(ep) => {
                assert_eq!(ep.pigeon_ids.len(), 4);
                assert_eq!(ep.holes.len(), 3);
                // every slot clique must be complete (all C(4,2)=6 mutexes)
                assert_eq!(ep.mutex_ids.len(), 3 * 6);
            }
            other => panic!("expected EmbeddedPigeonhole, got {:?}", other),
        }
    }

    #[test]
    fn emit_embedded_pigeonhole_produces_output() {
        let cnf = embedded_php_cnf(5, 3);
        let shape = detect_shape(&cnf, 4 * 10 + 3);
        let mut buf = Vec::new();
        emit_proof(&shape, cnf.len(), &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        assert!(s.starts_with("pseudo-Boolean proof version 3.0"));
        assert!(s.contains("embedded pigeonhole: 5 pigeons > 3 holes"));
        assert!(s.ends_with("end pseudo-Boolean proof;\n"));
        // 3 holes, each IH(3) base + IH(4),IH(5) recursive red = 2 reds/hole.
        let n_red = s.lines().filter(|l| l.starts_with("red ")).count();
        assert_eq!(n_red, 3 * 2);
    }

    #[test]
    fn embedded_pigeonhole_rejects_sat_ratio() {
        // P <= S (4 pigeons, 4 holes) is satisfiable — must NOT detect.
        let cnf = embedded_php_cnf(4, 4);
        assert_eq!(detect_shape(&cnf, 3 * 10 + 4), CnfShape::Unknown);
    }

    /// Embedded PHP with FLIPPED polarities (some literals negated, like a
    /// reshuffled fphp) — exercises the literal-level + component-recovery
    /// path.  Holes are NOT positionally aligned with respect to polarity,
    /// so this only detects if the cross-pigeon component recovery works.
    fn embedded_php_cnf_flipped(p: usize, s: usize) -> Vec<Vec<i32>> {
        let lit = |i: usize, j: usize| {
            let v = (i * 10 + j + 1) as i32;
            if (i + j) % 2 == 1 { -v } else { v }
        };
        let mut cs = Vec::new();
        for i in 0..p {
            cs.push((0..s).map(|j| lit(i, j)).collect());
        }
        for j in 0..s {
            for i1 in 0..p {
                for i2 in (i1 + 1)..p {
                    cs.push(vec![-lit(i1, j), -lit(i2, j)]);
                }
            }
        }
        cs
    }

    #[test]
    fn detect_and_emit_flipped_embedded_pigeonhole() {
        let cnf = embedded_php_cnf_flipped(5, 3); // 5 pigeons > 3 holes
        let shape = detect_shape(&cnf, 4 * 10 + 3);
        match &shape {
            CnfShape::EmbeddedPigeonhole(ep) => {
                assert_eq!(ep.pigeon_ids.len(), 5);
                assert_eq!(ep.holes.len(), 3);
                // at least one hole literal must be negative (flipped).
                assert!(ep.holes.iter().flatten().any(|&l| l < 0));
            }
            other => panic!("expected EmbeddedPigeonhole, got {:?}", other),
        }
        let mut buf = Vec::new();
        emit_proof(&shape, cnf.len(), &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        assert!(s.contains("embedded pigeonhole: 5 pigeons > 3 holes"));
        assert!(s.ends_with("end pseudo-Boolean proof;\n"));
    }

    /// Clique-coloring CNF (curated encoding): N vertices, K clique-slots,
    /// C colors; forces a K-clique that must be C-colored, UNSAT when K>C.
    fn clique_coloring_cnf(n: usize, k: usize, c: usize) -> Vec<Vec<i32>> {
        let edges: Vec<(usize, usize)> =
            (0..n).flat_map(|v| ((v + 1)..n).map(move |w| (v, w))).collect();
        let eid = |v: usize, w: usize| {
            edges.iter().position(|&e| e == (v, w)).unwrap() as i32 + 1
        };
        let base_cl = edges.len();
        let cq = |i: usize, v: usize| (base_cl + i * n + v + 1) as i32;
        let base_col = base_cl + k * n;
        let co = |v: usize, cc: usize| (base_col + v * c + cc + 1) as i32;
        let mut cs: Vec<Vec<i32>> = Vec::new();
        for i in 0..k {
            cs.push((0..n).map(|v| cq(i, v)).collect());
        }
        for i in 0..k {
            for v in 0..n {
                for w in (v + 1)..n {
                    cs.push(vec![-cq(i, v), -cq(i, w)]);
                }
            }
        }
        for v in 0..n {
            for i in 0..k {
                for j in (i + 1)..k {
                    cs.push(vec![-cq(i, v), -cq(j, v)]);
                }
            }
        }
        for v in 0..n {
            cs.push((0..c).map(|cc| co(v, cc)).collect());
        }
        for v in 0..n {
            for c1 in 0..c {
                for c2 in (c1 + 1)..c {
                    cs.push(vec![-co(v, c1), -co(v, c2)]);
                }
            }
        }
        for i in 0..k {
            for j in 0..k {
                if i == j {
                    continue;
                }
                for &(v, w) in &edges {
                    cs.push(vec![eid(v, w), -cq(i, v), -cq(j, w)]);
                }
            }
        }
        for &(v, w) in &edges {
            for cc in 0..c {
                cs.push(vec![-eid(v, w), -co(v, cc), -co(w, cc)]);
            }
        }
        cs
    }

    #[test]
    fn detect_and_emit_clique_coloring() {
        let cnf = clique_coloring_cnf(3, 3, 2); // 3-clique can't be 2-colored
        let nv = cnf.iter().flatten().map(|&l| l.unsigned_abs() as usize).max().unwrap();
        let shape = detect_shape(&cnf, nv);
        match &shape {
            CnfShape::CliqueColoring(cc) => {
                assert_eq!(cc.clique.len(), 3);       // K clique-slots
                assert_eq!(cc.color.len(), 3);        // N vertices
                assert_eq!(cc.color[0].len(), 2);     // C colors
            }
            other => panic!("expected CliqueColoring, got {:?}", other),
        }
        let mut buf = Vec::new();
        emit_proof(&shape, cnf.len(), &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        assert!(s.contains("clique-coloring two-level: composed PHP-3-2"));
        assert!(s.ends_with("end pseudo-Boolean proof;\n"));
    }

    #[test]
    fn clique_coloring_rejects_impossible_clique() {
        // Arity profile matching clique-coloring (5 arity-3 all-positive +
        // 3 arity-2 all-positive: N=3, K=5, C=2) but K=5 > N=3 is an
        // IMPOSSIBLE clique (can't pick 5 distinct vertices from 3) — the
        // PRP_40_40 false-positive class.  Must NOT be detected, so the
        // bare `--emit-cook-pbp` verdict can't wrongly claim UNSAT.
        let mut cnf: Vec<Vec<i32>> = Vec::new();
        for i in 0..5 {
            cnf.push(vec![3 * i + 1, 3 * i + 2, 3 * i + 3]); // clique-ish, arity 3
        }
        for j in 0..3 {
            cnf.push(vec![16 + 2 * j, 17 + 2 * j]); // color-ish, arity 2
        }
        assert_eq!(detect_shape(&cnf, 21), CnfShape::Unknown);
    }

    #[test]
    fn detect_and_emit_mutilated_chessboard() {
        // Imbalanced bipartite matching K_{3,2}: 3 white squares (deg 2) +
        // 2 black squares (deg 3), each edge in one white + one black, no
        // perfect matching (3 > 2).  Same shape as the mutilated chessboard.
        // edge vars: e_ij for white i (1..3), black j (1..2):
        //   1=e11 2=e12 3=e21 4=e22 5=e31 6=e32
        let cnf: Vec<Vec<i32>> = vec![
            vec![1, 2], vec![3, 4], vec![5, 6],              // white at-least-1
            vec![1, 3, 5], vec![2, 4, 6],                    // black at-least-1
            vec![-1, -2], vec![-3, -4], vec![-5, -6],        // white mutexes
            vec![-1, -3], vec![-1, -5], vec![-3, -5],        // black1 mutexes
            vec![-2, -4], vec![-2, -6], vec![-4, -6],        // black2 mutexes
        ];
        let shape = detect_shape(&cnf, 6);
        match &shape {
            CnfShape::MutilatedChessboard(mc) => {
                assert_eq!(mc.w, 3); // majority (white)
                assert_eq!(mc.b, 2); // minority (black)
            }
            other => panic!("expected MutilatedChessboard, got {:?}", other),
        }
        let mut buf = Vec::new();
        emit_proof(&shape, cnf.len(), &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        assert!(s.contains("mutilated chessboard / bipartite matching: 3 > 2"));
        assert!(s.ends_with("end pseudo-Boolean proof;\n"));
    }

    #[test]
    fn mutilated_rejects_balanced() {
        // Balanced bipartite matching K_{2,2} (W == B == 2): a perfect
        // matching EXISTS (SAT), so there is no imbalance refutation — must
        // NOT be detected.
        let cnf: Vec<Vec<i32>> = vec![
            vec![1, 2], vec![3, 4],                          // white at-least-1
            vec![1, 3], vec![2, 4],                          // black at-least-1
            vec![-1, -2], vec![-3, -4],                      // white mutexes
            vec![-1, -3], vec![-2, -4],                      // black mutexes
        ];
        assert_eq!(detect_shape(&cnf, 4), CnfShape::Unknown);
    }
}

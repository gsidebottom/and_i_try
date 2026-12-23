// The cone and rank measurement.  gen.py includes this file at the end of
// its copy of src/hydra_star/sim.rs, so the code sees the module's private
// items: Rel, Orientation, orient, substitute, from_constants, clause_masks
// and table_implies.  The solver uses nothing here.
//
// Under a reading, every variable that occurs is an input, a constant (unit
// propagation fixes it and no gate defines it) or defined by one gate.  A
// constraint is what the sweep tests: a unit clause on a defined or free
// variable, a clause no gate took, a clause of a table gate that says more
// than the gate, or a relation the orientation left over.  The cone support
// of a constraint is the set of inputs its variables depend on through the
// gates.  A variable is linear when an XOR gate or an affine table gate
// defines it from linear variables, inputs and constants; a constraint that
// is an XOR relation or a unit clause on linear variables is a linear
// equation on the inputs, and the GF(2) rank of those equations is the
// number of inputs they would remove.

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// The reading `solve` uses.
    Main,
    /// The reading from the constants with its own cap, whatever the other two need.
    Third,
}

/// The reading: everything `solve` has when it chooses an orientation.
struct ReadPlan {
    rels: Vec<Rel>,
    rel_cls: Vec<Vec<u32>>,
    plain_cls: Vec<u32>,
    used: Vec<bool>,
    fixed: Vec<i8>,
    occurs: Vec<bool>,
    order: Vec<(u32, u32)>,
    checks_rel: Vec<u32>,
    defined: Vec<bool>,
    reading: &'static str,
    as_written_inputs: usize,
    with_constants_inputs: usize,
    third_failed: Option<String>,
    n_xor: usize,
    n_and: usize,
    n_table: usize,
}

/// A constraint the sweep tests, by its variables.
enum ConKind {
    /// A unit clause: the variable, and whether its literal is positive.
    Lit(u32, bool),
    Clause(Vec<u32>),
    /// An XOR relation left as a constraint: its variables and its right side.
    Xor(Vec<u32>, bool),
    /// An AND/OR relation left as a constraint: output and the two arguments.
    And([u32; 3]),
}

/// A constraint, with the 1-based indices of the clauses it is read from.
struct Con {
    kind: ConKind,
    cls: Vec<u32>,
}

fn con_vars(c: &Con) -> Vec<u32> {
    match &c.kind {
        ConKind::Lit(v, _) => vec![*v],
        ConKind::Clause(vs) | ConKind::Xor(vs, _) => vs.clone(),
        ConKind::And(a) => a.to_vec(),
    }
}

/// The constraints, as `solve` builds its checks.  An XOR relation on four
/// variables that is left over is one constraint here where `solve` tests
/// its eight clauses one by one.
fn constraints(clauses: &[Vec<i32>], p: &ReadPlan) -> Vec<Con> {
    let vars = |c: &[i32]| -> Vec<u32> {
        let mut v: Vec<u32> = c.iter().map(|l| l.unsigned_abs()).collect();
        v.sort_unstable();
        v.dedup();
        v
    };
    let clause_con = |ci: u32| Con { kind: ConKind::Clause(vars(&clauses[ci as usize - 1])), cls: vec![ci] };
    let mut cons = Vec::new();
    for (ci, c) in clauses.iter().enumerate() {
        if c.len() == 1 {
            let v = c[0].unsigned_abs() as usize;
            if p.defined[v] || p.fixed[v] == 0 {
                cons.push(Con { kind: ConKind::Lit(v as u32, c[0] > 0), cls: vec![ci as u32 + 1] });
            }
        } else if !p.used[ci] {
            cons.push(clause_con(ci as u32 + 1));
        }
    }
    for &ci in &p.plain_cls {
        cons.push(clause_con(ci));
    }
    for &(v, ri) in &p.order {
        if let Rel::Table { v: vs, n, tt, .. } = &p.rels[ri as usize] {
            let n = *n as usize;
            let q = vs[..n].iter().position(|&x| x == v).unwrap();
            for &ci in &p.rel_cls[ri as usize] {
                let (pos, neg) = clause_masks(&vs[..n], &clauses[ci as usize - 1]);
                if !table_implies(n, q, tt[q], pos, neg) {
                    cons.push(clause_con(ci));
                }
            }
        }
    }
    for &ri in &p.checks_rel {
        let cls = p.rel_cls[ri as usize].clone();
        match &p.rels[ri as usize] {
            Rel::Xor { v, n, rhs } => cons.push(Con { kind: ConKind::Xor(v[..*n as usize].to_vec(), *rhs), cls }),
            Rel::And { out, a, b } => {
                cons.push(Con { kind: ConKind::And([out.unsigned_abs(), a.unsigned_abs(), b.unsigned_abs()]), cls })
            }
            Rel::Table { .. } => {
                for &ci in &p.rel_cls[ri as usize] {
                    cons.push(clause_con(ci));
                }
            }
        }
    }
    cons
}

/// The clauses of the cone of some variables: those of every gate the
/// variables depend on, 1-based and sorted, and the constants the cone
/// reads with their values.
fn cone_clauses(p: &ReadPlan, vars: &[u32], in_idx: &[u32], slot: &[u32], nvars: usize) -> (Vec<u32>, Vec<(u32, bool)>) {
    let mut seen = vec![false; nvars + 1];
    let mut stack: Vec<u32> = vars.to_vec();
    let mut cls: Vec<u32> = Vec::new();
    let mut consts: Vec<(u32, bool)> = Vec::new();
    while let Some(x) = stack.pop() {
        if seen[x as usize] {
            continue;
        }
        seen[x as usize] = true;
        match leaf(x, in_idx, slot) {
            Leaf::Input(_) => {}
            Leaf::Slot(s) => {
                let (v, ri) = p.order[s];
                cls.extend_from_slice(&p.rel_cls[ri as usize]);
                stack.extend(operands(&p.rels[ri as usize], v));
            }
            Leaf::Constant => consts.push((x, p.fixed[x as usize] > 0)),
        }
    }
    cls.sort_unstable();
    cls.dedup();
    (cls, consts)
}

/// The sweep of the cones within the input limit: how many and with what
/// budget, and where a certificate goes.
pub struct SweepOpt {
    /// The smallest distinct cones to sweep, plus the joint one; 0 for none.
    pub k: usize,
    /// The work limit of one sweep, word operations.
    pub work: f64,
    /// The time limit of one sweep, seconds.
    pub secs: u64,
    /// A directory for the certificate of a refuted cone, and the file name's stem.
    pub cert_dir: Option<String>,
    pub stem: String,
}

/// The sweep of a cone with the inputs `set`: the sub-formula of the gates
/// and constraints whose cones are within it, with the constants as units,
/// through the sim tactic alone.  The result as a JSON object.  A
/// refutation of the sub-formula refutes the formula, since every clause of
/// the sub-formula is a clause of the formula or a unit it implies.
fn sweep_cone(nvars: usize, clauses: &[Vec<i32>], p: &ReadPlan, cons: &[Con], small: &[(Vec<u32>, usize)], set: &[u32],
              in_idx: &[u32], slot: &[u32], max_inputs: usize, opt: &SweepOpt, index: usize) -> String {
    let subset = |s: &[u32]| s.iter().all(|x| set.binary_search(x).is_ok());
    let members: Vec<usize> = small.iter().filter(|(s, _)| subset(s)).map(|&(_, i)| i).collect();
    let mut vars: Vec<u32> = members.iter().flat_map(|&i| con_vars(&cons[i])).collect();
    vars.sort_unstable();
    vars.dedup();
    let (mut ids, consts) = cone_clauses(p, &vars, in_idx, slot, nvars);
    ids.extend(members.iter().flat_map(|&i| cons[i].cls.iter().copied()));
    ids.sort_unstable();
    ids.dedup();
    let mut sub: Vec<Vec<i32>> = ids.iter().map(|&ci| clauses[ci as usize - 1].clone()).collect();
    sub.extend(consts.iter().map(|&(v, b)| vec![if b { v as i32 } else { -(v as i32) }]));
    let t = Instant::now();
    let deadline = Some(Instant::now() + std::time::Duration::from_secs(opt.secs));
    let o = SimOptions { max_inputs, max_work: opt.work, threads: 1, deadline, ..SimOptions::default() };
    let (mut verdict, sim_inputs) = match solve(nvars, &sub, &o) {
        Sim::NotApplicable(why) => (format!("na: {}", why), None),
        Sim::Sat { model, stats } => {
            let ok = sub.iter().all(|c| c.iter().any(|&l| model[l.unsigned_abs() as usize - 1] == (l > 0)));
            (if ok { "SAT".to_string() } else { "SAT but the model fails the sub-formula".to_string() }, Some(stats.inputs))
        }
        Sim::Exhausted { stats, cert } => {
            let mut verdict = match cert.check_static(&sub) {
                Ok(()) => "UNSAT".to_string(),
                Err(e) => format!("UNSAT but the certificate fails the static checks: {}", e),
            };
            if let Some(dir) = &opt.cert_dir {
                let path = format!("{}/{}_cone{}.esim", dir, opt.stem, index);
                match std::fs::File::create(&path) {
                    Ok(f) => {
                        let mut w = std::io::BufWriter::new(f);
                        cert.write(&mut w).and_then(|_| w.flush()).unwrap_or_else(|e| verdict.push_str(&format!("; certificate not written: {}", e)));
                    }
                    Err(e) => verdict.push_str(&format!("; certificate not written: {}", e)),
                }
            }
            (verdict, Some(stats.inputs))
        }
        Sim::Timeout { stats } => (format!("timeout after {:.3e} of {:.3e} patterns", stats.tested, stats.patterns), Some(stats.inputs)),
    };
    // the sub-formula of every cone the sweep does not satisfy, for another solver to decide
    if let Some(dir) = &opt.cert_dir {
        if verdict != "SAT" {
            let cnf = format!("{}/{}_cone{}.cnf", dir, opt.stem, index);
            let mut text = format!("p cnf {} {}\n", nvars, sub.len());
            for c in &sub {
                for l in c {
                    text.push_str(&l.to_string());
                    text.push(' ');
                }
                text.push_str("0\n");
            }
            std::fs::write(&cnf, text).unwrap_or_else(|e| verdict.push_str(&format!("; sub-formula not written: {}", e)));
        }
    }
    format!("{{\"inputs\":{},\"constraints\":{},\"clauses\":{},\"sim_inputs\":{},\"verdict\":{},\"s\":{:.3}}}", set.len(), members.len(),
            sub.len(), json_opt(sim_inputs), json_str(&verdict), t.elapsed().as_secs_f64())
}

/// The variables a relation reads when it defines `v`.
fn operands(r: &Rel, v: u32) -> Vec<u32> {
    match r {
        Rel::Xor { v: vs, n, .. } => vs[..*n as usize].iter().copied().filter(|&x| x != v).collect(),
        Rel::Table { v: vs, n, .. } => vs[..*n as usize].iter().copied().filter(|&x| x != v).collect(),
        Rel::And { a, b, .. } => vec![a.unsigned_abs(), b.unsigned_abs()],
    }
}

/// The union of two sorted lists.
fn union(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        if j == b.len() || (i < a.len() && a[i] < b[j]) {
            out.push(a[i]);
            i += 1;
        } else if i == a.len() || b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
            j += 1;
        }
    }
    out
}

/// The symmetric difference of two sorted lists.
fn sym_diff(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        if j == b.len() || (i < a.len() && a[i] < b[j]) {
            out.push(a[i]);
            i += 1;
        } else if i == a.len() || b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            i += 1;
            j += 1;
        }
    }
    out
}

/// An exact support set is kept up to this many inputs.
const SMALL: usize = 512;
/// Supports are bit sets over the inputs up to this many inputs, sorted lists beyond.
const DENSE_INPUTS: usize = 8192;
/// A linear form is kept up to this many inputs.
const LIN_CAP: usize = 4096;

/// The cone supports of the defined variables, by their slot in the order.
enum Sup {
    /// `words` words a variable: bit i is input i.
    Dense { words: usize, bits: Vec<u64> },
    /// Sorted input numbers, `None` beyond SMALL inputs.
    Sparse(Vec<Option<Vec<u32>>>),
}

/// What a variable is under the reading: an input, defined at a slot of the order, or a constant.
enum Leaf {
    Input(u32),
    Slot(usize),
    Constant,
}

fn leaf(x: u32, in_idx: &[u32], slot: &[u32]) -> Leaf {
    if in_idx[x as usize] != u32::MAX {
        Leaf::Input(in_idx[x as usize])
    } else if slot[x as usize] != u32::MAX {
        Leaf::Slot(slot[x as usize] as usize)
    } else {
        Leaf::Constant
    }
}

impl Sup {
    /// The support of a set of variables: its size when known, and the set
    /// itself when it has at most SMALL inputs.  A slot must be earlier than
    /// `upto`, the number of slots computed so far.
    fn of(&self, vars: &[u32], in_idx: &[u32], slot: &[u32], upto: usize) -> (Option<usize>, Option<Vec<u32>>) {
        match self {
            Sup::Dense { words, bits } => {
                let mut acc = vec![0u64; *words];
                for &x in vars {
                    match leaf(x, in_idx, slot) {
                        Leaf::Input(i) => acc[i as usize / 64] |= 1 << (i % 64),
                        Leaf::Slot(s) => {
                            assert!(s < upto, "variable {} is used before the order defines it", x);
                            for w in 0..*words {
                                acc[w] |= bits[s * words + w];
                            }
                        }
                        Leaf::Constant => {}
                    }
                }
                let n: usize = acc.iter().map(|w| w.count_ones() as usize).sum();
                let set = (n <= SMALL).then(|| (0..words * 64).filter(|&i| acc[i / 64] >> (i % 64) & 1 == 1).map(|i| i as u32).collect());
                (Some(n), set)
            }
            Sup::Sparse(sets) => {
                let mut acc: Option<Vec<u32>> = Some(Vec::new());
                for &x in vars {
                    let Some(a) = acc.as_ref() else { break };
                    let next = match leaf(x, in_idx, slot) {
                        Leaf::Input(i) => Some(union(a, &[i])),
                        Leaf::Slot(s) => {
                            assert!(s < upto, "variable {} is used before the order defines it", x);
                            sets[s].as_ref().map(|t| union(a, t))
                        }
                        Leaf::Constant => continue,
                    };
                    acc = next.filter(|u| u.len() <= SMALL);
                }
                (acc.as_ref().map(|a| a.len()), acc)
            }
        }
    }

    /// The supports of every defined variable, in the order.
    fn build(p: &ReadPlan, in_idx: &[u32], slot: &[u32], n_in: usize) -> Sup {
        if n_in <= DENSE_INPUTS {
            let words = n_in.div_ceil(64).max(1);
            let mut sup = Sup::Dense { words, bits: Vec::with_capacity(p.order.len() * words) };
            for (k, &(v, ri)) in p.order.iter().enumerate() {
                let ops = operands(&p.rels[ri as usize], v);
                let mut acc = vec![0u64; words];
                let Sup::Dense { bits, .. } = &mut sup else { unreachable!() };
                for &x in &ops {
                    match leaf(x, in_idx, slot) {
                        Leaf::Input(i) => acc[i as usize / 64] |= 1 << (i % 64),
                        Leaf::Slot(s) => {
                            assert!(s < k, "variable {} is used before the order defines it", x);
                            for w in 0..words {
                                acc[w] |= bits[s * words + w];
                            }
                        }
                        Leaf::Constant => {}
                    }
                }
                bits.extend_from_slice(&acc);
            }
            sup
        } else {
            let mut sets: Vec<Option<Vec<u32>>> = Vec::with_capacity(p.order.len());
            for (k, &(v, ri)) in p.order.iter().enumerate() {
                let ops = operands(&p.rels[ri as usize], v);
                let tmp = Sup::Sparse(std::mem::take(&mut sets));
                let (_, set) = tmp.of(&ops, in_idx, slot, k);
                let Sup::Sparse(back) = tmp else { unreachable!() };
                sets = back;
                sets.push(set);
            }
            Sup::Sparse(sets)
        }
    }
}

/// The number of inputs some constraint's cone reaches.
fn relevant_inputs(p: &ReadPlan, cons: &[Con], in_idx: &[u32], slot: &[u32], nvars: usize) -> usize {
    let mut seen = vec![false; nvars + 1];
    let mut stack: Vec<u32> = cons.iter().flat_map(con_vars).collect();
    let mut count = 0;
    while let Some(x) = stack.pop() {
        if seen[x as usize] {
            continue;
        }
        seen[x as usize] = true;
        match leaf(x, in_idx, slot) {
            Leaf::Input(_) => count += 1,
            Leaf::Slot(s) => {
                let (v, ri) = p.order[s];
                stack.extend(operands(&p.rels[ri as usize], v));
            }
            Leaf::Constant => {}
        }
    }
    count
}

/// A linear form: the inputs whose parity it is, sorted, and the constant.
type Form = (Vec<u32>, bool);

/// The affine function a table is, if any: the arguments in its parity and the constant.
fn affine_table(k: usize, tt: u16) -> Option<(u8, bool)> {
    for s in 0..1u8 << k {
        for c in [false, true] {
            if (0..1usize << k).all(|m| (tt >> m & 1 == 1) == (((m as u8 & s).count_ones() % 2 == 1) ^ c)) {
                return Some((s, c));
            }
        }
    }
    None
}

/// The linear forms of the defined variables, by slot; `None` where a
/// variable is not linear or its form has more than LIN_CAP inputs.  Then
/// the counts of linear, nonlinear and over-long variables.
fn linear_forms(p: &ReadPlan, in_idx: &[u32], slot: &[u32]) -> (Vec<Option<Form>>, usize, usize, usize) {
    let mut forms: Vec<Option<Form>> = Vec::with_capacity(p.order.len());
    let (mut linear, mut nonlinear, mut long) = (0, 0, 0);
    for (k, &(v, ri)) in p.order.iter().enumerate() {
        let form_of = |x: u32, forms: &[Option<Form>]| -> Option<Form> {
            match leaf(x, in_idx, slot) {
                Leaf::Input(i) => Some((vec![i], false)),
                Leaf::Slot(s) => {
                    assert!(s < k, "variable {} is used before the order defines it", x);
                    forms[s].clone()
                }
                Leaf::Constant => Some((Vec::new(), p.fixed[x as usize] > 0)),
            }
        };
        // the arguments in the parity, and the constant
        let parts: Option<(Vec<u32>, bool)> = match &p.rels[ri as usize] {
            Rel::Xor { v: vs, n, rhs } => Some((vs[..*n as usize].iter().copied().filter(|&x| x != v).collect(), *rhs)),
            Rel::And { .. } => None,
            Rel::Table { v: vs, n, tt, .. } => {
                let n = *n as usize;
                let q = vs[..n].iter().position(|&x| x == v).unwrap();
                let args: Vec<u32> = (0..n).filter(|&j| j != q).map(|j| vs[j]).collect();
                affine_table(n - 1, tt[q]).map(|(s, c)| ((0..n - 1).filter(|&j| s >> j & 1 == 1).map(|j| args[j]).collect(), c))
            }
        };
        let form = parts.and_then(|(args, c)| {
            let mut acc: Form = (Vec::new(), c);
            for x in args {
                let (set, k) = form_of(x, &forms)?;
                acc = (sym_diff(&acc.0, &set), acc.1 ^ k);
            }
            Some(acc)
        });
        match &form {
            None => nonlinear += 1,
            Some((set, _)) if set.len() > LIN_CAP => long += 1,
            Some(_) => linear += 1,
        }
        forms.push(form.filter(|(set, _)| set.len() <= LIN_CAP));
    }
    (forms, linear, nonlinear, long)
}

/// The rank of a system of linear equations over GF(2), whether it is
/// inconsistent, and whether it was too large and skipped.
fn gf2_rank(eqs: &[(Vec<u32>, bool)]) -> (usize, bool, bool) {
    let mut cols: Vec<u32> = eqs.iter().flat_map(|(s, _)| s.iter().copied()).collect();
    cols.sort_unstable();
    cols.dedup();
    let c = cols.len();
    let words = (c + 1).div_ceil(64); // the last bit is the right side
    if eqs.len() as f64 * eqs.len().min(c + 1) as f64 * words as f64 > 4e10 {
        return (0, false, true);
    }
    let mut basis: Vec<(usize, Vec<u64>)> = Vec::new(); // pivot bit, row
    let mut inconsistent = false;
    for (set, rhs) in eqs {
        let mut row = vec![0u64; words];
        for x in set {
            let i = cols.binary_search(x).unwrap();
            row[i / 64] |= 1 << (i % 64);
        }
        if *rhs {
            row[c / 64] |= 1 << (c % 64);
        }
        for (piv, b) in &basis {
            if row[piv / 64] >> (piv % 64) & 1 == 1 {
                for w in 0..words {
                    row[w] ^= b[w];
                }
            }
        }
        let piv = (0..c).find(|&i| row[i / 64] >> (i % 64) & 1 == 1);
        match piv {
            Some(piv) => basis.push((piv, row)),
            None => inconsistent |= row[c / 64] >> (c % 64) & 1 == 1,
        }
    }
    (basis.len(), inconsistent, false)
}

fn json_str(s: &str) -> String {
    let mut out = String::from("\"");
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 32 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn json_opt(n: Option<usize>) -> String {
    n.map_or("null".to_string(), |n| n.to_string())
}

/// The measurement of a formula under a reading, as one JSON object.
/// `mode` is "main" or "third"; `max_inputs` is the input limit of the
/// sweep, the size a cone is within; `third_cap` bounds the reading from
/// the constants in mode third; `sweep` says which cones to sweep.
pub fn run(nvars: usize, clauses: &[Vec<i32>], mode: &str, max_inputs: usize, third_cap: usize, sweep: &SweepOpt) -> String {
    let m = match mode {
        "main" => Mode::Main,
        "third" => Mode::Third,
        _ => panic!("the mode is main or third"),
    };
    let t = Instant::now();
    let p = match read_plan(nvars, clauses, m, max_inputs, third_cap) {
        Ok(p) => p,
        Err(why) => {
            return format!("{{\"mode\":{},\"nvars\":{},\"nclauses\":{},\"not_applicable\":{},\"read_s\":{:.3}}}",
                           json_str(mode), nvars, clauses.len(), json_str(&why), t.elapsed().as_secs_f64());
        }
    };
    let read_s = t.elapsed().as_secs_f64();
    // ---- inputs, constants and slots
    let mut in_idx = vec![u32::MAX; nvars + 1];
    let mut n_in = 0usize;
    let mut n_const = 0usize;
    for v in 1..=nvars {
        if p.occurs[v] && !p.defined[v] {
            if p.fixed[v] == 0 {
                in_idx[v] = n_in as u32;
                n_in += 1;
            } else {
                n_const += 1;
            }
        }
    }
    let mut slot = vec![u32::MAX; nvars + 1];
    for (k, &(v, _)) in p.order.iter().enumerate() {
        slot[v as usize] = k as u32;
    }
    for v in 1..=nvars {
        assert!(!p.defined[v] || slot[v] != u32::MAX, "variable {} is defined but not in the order", v);
    }
    // ---- constraints and their cone supports
    let cons = constraints(clauses, &p);
    let (mut n_lit, mut n_clause, mut n_xor, mut n_and) = (0, 0, 0, 0);
    for c in &cons {
        match c.kind {
            ConKind::Lit(..) => n_lit += 1,
            ConKind::Clause(_) => n_clause += 1,
            ConKind::Xor(..) => n_xor += 1,
            ConKind::And(_) => n_and += 1,
        }
    }
    let sup = Sup::build(&p, &in_idx, &slot, n_in);
    let exact = matches!(sup, Sup::Dense { .. });
    let bounds = [20usize, 40, 64, 128, 256, 512];
    let mut hist = [0usize; 7]; // up to each bound, then over 512 or unknown
    let (mut s_min, mut s_max, mut zero) = (usize::MAX, Some(0usize), 0usize);
    let mut small_sets: Vec<(Vec<u32>, usize)> = Vec::new(); // the exact sets within max_inputs, with the constraint
    for (i, c) in cons.iter().enumerate() {
        let (size, set) = sup.of(&con_vars(c), &in_idx, &slot, p.order.len());
        match size {
            Some(n) => {
                s_min = s_min.min(n);
                s_max = s_max.map(|m| m.max(n));
                if n == 0 {
                    zero += 1;
                }
                hist[bounds.iter().position(|&b| n <= b).unwrap_or(6)] += 1;
            }
            None => {
                s_max = None;
                hist[6] += 1;
            }
        }
        if let Some(set) = set {
            if set.len() <= max_inputs {
                small_sets.push((set, i));
            }
        }
    }
    let within = small_sets.len();
    // the most constraints whose cones together are within the limit: the smallest first
    small_sets.sort_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(&b.0)));
    let mut joint: Vec<u32> = Vec::new();
    let mut joint_count = 0usize;
    for (s, _) in &small_sets {
        let u = union(&joint, s);
        if u.len() <= max_inputs {
            joint = u;
            joint_count += 1;
        }
    }
    let relevant = relevant_inputs(&p, &cons, &in_idx, &slot, nvars);
    // ---- the sweeps of the smallest distinct cones, and of the joint one
    let mut sweeps: Vec<String> = Vec::new();
    if sweep.k > 0 {
        let mut distinct: Vec<&Vec<u32>> = Vec::new();
        for (s, _) in &small_sets {
            if distinct.last() != Some(&s) {
                distinct.push(s);
            }
        }
        let mut todo: Vec<Vec<u32>> = distinct.iter().take(sweep.k).map(|s| (*s).clone()).collect();
        if joint_count > 0 && !todo.contains(&joint) {
            todo.push(joint.clone());
        }
        for (i, set) in todo.iter().enumerate() {
            sweeps.push(sweep_cone(nvars, clauses, &p, &cons, &small_sets, set, &in_idx, &slot, max_inputs, sweep, i));
        }
    }
    // ---- the linear equations on the inputs
    let (forms, lin_vars, nonlin_vars, long_forms) = linear_forms(&p, &in_idx, &slot);
    let form_of = |x: u32| -> Option<Form> {
        match leaf(x, &in_idx, &slot) {
            Leaf::Input(i) => Some((vec![i], false)),
            Leaf::Slot(s) => forms[s].clone(),
            Leaf::Constant => Some((Vec::new(), p.fixed[x as usize] > 0)),
        }
    };
    let mut eqs: Vec<(Vec<u32>, bool)> = Vec::new();
    let (mut xor_linear, mut lit_linear) = (0usize, 0usize);
    for c in &cons {
        let eq = match &c.kind {
            ConKind::Xor(vs, rhs) => {
                let mut acc: Form = (Vec::new(), *rhs);
                let mut ok = true;
                for &x in vs {
                    match form_of(x) {
                        Some((set, k)) => acc = (sym_diff(&acc.0, &set), acc.1 ^ k),
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                ok.then(|| {
                    xor_linear += 1;
                    acc
                })
            }
            ConKind::Lit(v, pos) => form_of(*v).map(|(set, k)| {
                lit_linear += 1;
                (set, k ^ pos)
            }),
            _ => None,
        };
        if let Some(e) = eq {
            eqs.push(e);
        }
    }
    let (rank, inconsistent, rank_skipped) = gf2_rank(&eqs);
    let total_s = t.elapsed().as_secs_f64();
    let mut o = String::from("{");
    let mut field = |k: &str, v: String| {
        if o.len() > 1 {
            o.push(',');
        }
        o.push_str(&json_str(k));
        o.push(':');
        o.push_str(&v);
    };
    field("mode", json_str(mode));
    field("reading", json_str(p.reading));
    field("third_failed", p.third_failed.as_deref().map_or("null".to_string(), json_str));
    field("nvars", nvars.to_string());
    field("nclauses", clauses.len().to_string());
    field("gates_xor", p.n_xor.to_string());
    field("gates_and", p.n_and.to_string());
    field("gates_table", p.n_table.to_string());
    field("as_written_inputs", p.as_written_inputs.to_string());
    field("with_constants_inputs", p.with_constants_inputs.to_string());
    field("inputs", n_in.to_string());
    field("constants", n_const.to_string());
    field("defined", p.order.len().to_string());
    field("constraints", cons.len().to_string());
    field("con_lit", n_lit.to_string());
    field("con_clause", n_clause.to_string());
    field("con_xor", n_xor.to_string());
    field("con_and", n_and.to_string());
    field("support_exact", exact.to_string());
    field("support_hist", format!("{{\"le20\":{},\"le40\":{},\"le64\":{},\"le128\":{},\"le256\":{},\"le512\":{},\"over\":{}}}",
                                  hist[0], hist[1], hist[2], hist[3], hist[4], hist[5], hist[6]));
    field("support_min", json_opt((s_min != usize::MAX).then_some(s_min)));
    field("support_max", json_opt(s_max));
    field("zero_support", zero.to_string());
    field("within_limit", within.to_string());
    field("joint_count", joint_count.to_string());
    field("joint_inputs", joint.len().to_string());
    field("relevant_inputs", relevant.to_string());
    field("linear_vars", lin_vars.to_string());
    field("nonlinear_vars", nonlin_vars.to_string());
    field("long_forms", long_forms.to_string());
    field("xor_linear", xor_linear.to_string());
    field("lit_linear", lit_linear.to_string());
    field("equations", eqs.len().to_string());
    field("rank", rank.to_string());
    field("inconsistent", inconsistent.to_string());
    field("rank_skipped", rank_skipped.to_string());
    if sweep.k > 0 {
        field("sweeps", format!("[{}]", sweeps.join(",")));
    }
    field("read_s", format!("{:.3}", read_s));
    field("total_s", format!("{:.3}", total_s));
    o.push('}');
    o
}

#[cfg(test)]
mod cone_tests {
    use super::*;

    fn no_sweep() -> SweepOpt {
        SweepOpt { k: 0, work: 0.0, secs: 0, cert_dir: None, stem: String::new() }
    }

    fn parse(json: &str, key: &str) -> String {
        let k = format!("\"{}\":", key);
        let i = json.find(&k).unwrap_or_else(|| panic!("no field {}", key)) + k.len();
        let rest = &json[i..];
        let end = rest.find(|c| c == ',' || c == '}').unwrap();
        rest[..end].to_string()
    }

    /// a ^ b ^ p = 0, a ^ p = r and b ^ p = s with r and s constants: three
    /// XOR relations on the three free variables a, b, p.  Every reading
    /// makes p the input and defines two of the variables from it; the third
    /// relation, or the unit on a constant a gate defines, is the linear
    /// equation p = r ^ s on the input: rank 1.  Then t = c & p with c a
    /// second input, and the lone clause (t | a): a constraint whose cone
    /// has the two inputs.
    #[test]
    fn supports_and_rank_of_a_small_circuit() {
        let xor3 = |a: i32, b: i32, c: i32, rhs: bool| -> Vec<Vec<i32>> {
            // a ^ b ^ c = rhs: forbid the assignments of the other parity
            (0..8u32).filter(|m| (m.count_ones() % 2 == 1) != rhs)
                .map(|m| [a, b, c].iter().enumerate().map(|(i, &x)| if m >> i & 1 == 1 { -x } else { x }).collect())
                .collect()
        };
        // a = 1, b = 2, p = 3, r = 4, s = 5, c = 6, t = 7
        let mut cls: Vec<Vec<i32>> = Vec::new();
        cls.extend(xor3(1, 2, 3, false));
        cls.extend(xor3(1, 3, 4, false));
        cls.extend(xor3(2, 3, 5, false));
        cls.extend([vec![4], vec![-5]]); // r = 1, s = 0
        cls.extend([vec![7, -6, -3], vec![-7, 6], vec![-7, 3]]); // t = c & p
        cls.push(vec![7, 1]); // (t | a)
        for mode in ["main", "third"] {
            let json = run(7, &cls, mode, 40, 1000, &no_sweep());
            assert_eq!(parse(&json, "inputs"), "2", "{json}");
            assert_eq!(parse(&json, "constraints"), "2", "{json}");
            assert_eq!(parse(&json, "con_clause"), "1", "{json}");
            assert_eq!(parse(&json, "support_min"), "1", "{json}");
            assert_eq!(parse(&json, "support_max"), "2", "{json}");
            assert_eq!(parse(&json, "zero_support"), "0", "{json}");
            assert_eq!(parse(&json, "within_limit"), "2", "{json}");
            assert_eq!(parse(&json, "joint_count"), "2", "{json}");
            assert_eq!(parse(&json, "joint_inputs"), "2", "{json}");
            assert_eq!(parse(&json, "relevant_inputs"), "2", "{json}");
            assert_eq!(parse(&json, "nonlinear_vars"), "1", "{json}");
            assert_eq!(parse(&json, "equations"), "1", "{json}");
            assert_eq!(parse(&json, "rank"), "1", "{json}");
            assert_eq!(parse(&json, "inconsistent"), "false", "{json}");
        }
        // from the constants, the third relation is the constraint; as written, the unit on the constant a gate defines
        let json = run(7, &cls, "third", 40, 1000, &no_sweep());
        assert_eq!(parse(&json, "reading"), "\"from_constants\"", "{json}");
        assert_eq!(parse(&json, "con_xor"), "1", "{json}");
        assert_eq!(parse(&json, "constants"), "2", "{json}");
        let json = run(7, &cls, "main", 40, 1000, &no_sweep());
        assert_eq!(parse(&json, "reading"), "\"as_written\"", "{json}");
        assert_eq!(parse(&json, "con_lit"), "1", "{json}");
        assert_eq!(parse(&json, "constants"), "1", "{json}");
    }

    /// p = a ^ b and q = a & b, with three clauses on p and q padded by
    /// four constants that units make false: (p | q), (-q | p) and (-p | q),
    /// which together exclude every value of a and b.  The cone of each
    /// clause has the two inputs, and its sweep refutes the sub-formula.
    /// Without the third clause the sub-formula is satisfiable.
    #[test]
    fn a_cone_is_swept_as_a_sub_formula() {
        let xor3 = |a: i32, b: i32, c: i32| -> Vec<Vec<i32>> {
            (0..8u32).filter(|m| m.count_ones() % 2 == 1)
                .map(|m| [a, b, c].iter().enumerate().map(|(i, &x)| if m >> i & 1 == 1 { -x } else { x }).collect())
                .collect()
        };
        // a = 1, b = 2, p = 3, q = 4, the constants 5..8
        let mut cls: Vec<Vec<i32>> = Vec::new();
        cls.extend(xor3(1, 2, 3));
        cls.extend([vec![4, -1, -2], vec![-4, 1], vec![-4, 2]]);
        cls.extend([vec![-5], vec![-6], vec![-7], vec![-8]]);
        cls.push(vec![3, 4, 5, 6, 7, 8]);
        cls.push(vec![-4, 3, 5, 6, 7, 8]);
        let sat = cls.clone();
        cls.push(vec![-3, 4, 5, 6, 7, 8]);
        let sweep = SweepOpt { k: 2, work: 1e9, secs: 10, cert_dir: None, stem: String::new() };
        let json = run(8, &cls, "main", 40, 1000, &sweep);
        assert_eq!(parse(&json, "inputs"), "2", "{json}");
        assert_eq!(parse(&json, "constants"), "4", "{json}");
        assert_eq!(parse(&json, "constraints"), "3", "{json}");
        assert_eq!(parse(&json, "support_max"), "2", "{json}");
        let sweeps = &json[json.find("\"sweeps\":").unwrap()..];
        assert!(sweeps.starts_with("\"sweeps\":[{\"inputs\":2,\"constraints\":3,\"clauses\":14,\"sim_inputs\":2,\"verdict\":\"UNSAT\""), "{json}");
        assert_eq!(sweeps.matches("\"inputs\":").count(), 1, "one cone, and it is the joint one: {json}");
        let json = run(8, &sat, "main", 40, 1000, &sweep);
        let sweeps = &json[json.find("\"sweeps\":").unwrap()..];
        assert!(sweeps.starts_with("\"sweeps\":[{\"inputs\":2,\"constraints\":2,\"clauses\":13,\"sim_inputs\":2,\"verdict\":\"SAT\""), "{json}");
    }

    /// Three equations on three inputs, the third the sum of the first two:
    /// rank 2; with its right side flipped, inconsistent.
    #[test]
    fn gf2_rank_of_dependent_equations() {
        let eqs = vec![(vec![0u32, 1], true), (vec![1, 2], false), (vec![0, 2], true)];
        assert_eq!(gf2_rank(&eqs), (2, false, false));
        let eqs = vec![(vec![0u32, 1], true), (vec![1, 2], false), (vec![0, 2], false)];
        assert_eq!(gf2_rank(&eqs), (2, true, false));
        assert_eq!(gf2_rank(&[]), (0, false, false));
        assert_eq!(gf2_rank(&[(vec![], true)]), (0, true, false));
    }

    /// The same circuit with x3 ^ x5 = 1 and x4 = 0 as a unit: x5 = x4 ^ x3
    /// gives x3 ^ x5 = x4 = 0, against the constraint: inconsistent.
    #[test]
    fn an_inconsistent_linear_system_is_reported() {
        let xor3 = |a: i32, b: i32, c: i32| -> Vec<Vec<i32>> {
            (0..8u32).filter(|m| m.count_ones() % 2 == 1)
                .map(|m| [a, b, c].iter().enumerate().map(|(i, &x)| if m >> i & 1 == 1 { -x } else { x }).collect())
                .collect()
        };
        let mut cls: Vec<Vec<i32>> = Vec::new();
        cls.extend(xor3(1, 2, 3));
        cls.extend(xor3(4, 3, 5));
        cls.extend([vec![3, 5], vec![-3, -5], vec![-4]]);
        // another gate so that the unit on x4 is not the only thing: x6 = x1 & x2
        cls.extend([vec![6, -1, -2], vec![-6, 1], vec![-6, 2]]);
        let json = run(6, &cls, "main", 40, 1000, &no_sweep());
        assert_eq!(parse(&json, "inconsistent"), "true", "{json}");
    }

    #[test]
    fn affine_tables_are_recognised() {
        // the 3-argument parity: bit m is popcount(m) odd
        let parity: u16 = (0..8).filter(|m: &u32| m.count_ones() % 2 == 1).map(|m| 1 << m).sum();
        assert_eq!(affine_table(3, parity), Some((7, false)));
        assert_eq!(affine_table(3, !parity & 0xff), Some((7, true)));
        // a majority is not affine
        let maj: u16 = (0..8).filter(|m: &u32| m.count_ones() >= 2).map(|m| 1 << m).sum();
        assert_eq!(affine_table(3, maj), None);
        // the 2-argument AND is not affine; a ^ 1 with a 1-argument table is
        assert_eq!(affine_table(2, 0b1000), None);
        assert_eq!(affine_table(1, 0b01), Some((1, true)));
    }
}

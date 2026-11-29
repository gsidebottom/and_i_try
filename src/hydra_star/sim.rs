//! The `sim` tactic: exhaustive simulation of a circuit with few inputs.
//!
//! Where every variable of a formula is the output of a gate that its
//! clauses spell out (an XOR of up to four variables, an AND/OR of two
//! literals, or any function of up to four variables), the formula is a
//! circuit, and the only freedom is in the
//! variables no gate defines: its inputs.  With few inputs (the SAT
//! Competition 2026 "xor-shifting" family has 32) every input pattern can be
//! tried, 64 to a machine word.
//!
//! * Gates are read off the clauses: a complete XOR encoding (2^(k-1)
//!   clauses over k variables, one parity of negations), or
//!   `(x | -a | -b), (-x | a), (-x | b)` in any polarities.  A three-variable
//!   XOR also counts when one of its four clauses is missing and a clause on
//!   two of that clause's literals is there instead.
//! * Cells: from the clauses no gate took, a set of at most five variables
//!   over which some variable is a function of the others.  A variable is a
//!   function of the others when, under every assignment of the others, a
//!   clause inside the set has all its other literals false and so forces
//!   it.  The counters of cardinality encodings are made of such cells.
//! * Orientation is by peeling: a gate may define one of its variables (any
//!   of them for an XOR, the output for an AND/OR); a gate with such a
//!   variable that occurs in no other remaining gate defines it and is
//!   removed, to be evaluated after the rest.  A circuit always has such a
//!   gate, whatever its variables are called.  Gates left when none
//!   qualifies become constraints; variables no gate defines are the inputs.
//! * Unit clauses and clauses in no gate, of any length, are constraints.
//! * A variable no gate defines but unit propagation fixes is a constant,
//!   not an input (an encoding's pinned zeros and ones).
//! * Pinned gates are definitions too.  With the constants substituted, a
//!   gate whose output is pinned relates its inputs (an XOR with a known
//!   output makes one input a function of the other), and an AND with an
//!   input known true is an equivalence that can be read either way.  The
//!   tactic orients the gates both as written and with the constants
//!   substituted, and keeps the reading with fewer inputs, and on a tie the
//!   one with fewer constraints.
//!
//! A pattern that passes every constraint gives a model by evaluating the
//! circuit once; the caller checks it against every clause, so a wrong
//! recognition can cost time but cannot produce a wrong SAT.  When no
//! pattern passes, the formula is unsatisfiable (the gates and constraints
//! are all implied by its clauses), and `Exhausted` carries an ESIM
//! certificate of that ([`EsimCert`]): the constants with the clauses that
//! force them, the inputs, the gates in evaluation order with the clauses
//! that justify them, and the clauses tested.  The checker `esim_check`
//! (`proof/Esim`, proved sound in Lean) verifies the justifications and
//! re-runs the sweep.

use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct SimOptions {
    pub max_inputs: usize,
    /// Upper bound on word operations (patterns / 64 x gates and constraints).
    pub max_work: f64,
    pub threads: usize,
    pub deadline: Option<Instant>,
}

impl Default for SimOptions {
    fn default() -> Self {
        SimOptions { max_inputs: 40, max_work: 1.0e12, threads: 1, deadline: None }
    }
}

#[derive(Clone, Debug, Default)]
pub struct SimStats {
    pub xor_gates: usize,
    pub and_gates: usize,
    /// Functions of up to four variables read as cells.
    pub cells: usize,
    pub constraints: usize,
    pub inputs: usize,
    /// Undefined variables that unit propagation fixes.
    pub constants: usize,
    /// The reading with the constants substituted into the gates was used.
    pub substituted: bool,
    pub patterns: f64,
    pub tested: f64,
    pub seconds: f64,
}

pub enum Sim {
    NotApplicable(String),
    Sat { model: Vec<bool>, stats: SimStats },
    /// Every input pattern fails a constraint: unsatisfiable, with the certificate.
    Exhausted { stats: SimStats, cert: EsimCert },
    Timeout { stats: SimStats },
}

/// A gate of an ESIM certificate, with the 1-based indices of the clauses that justify it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EsimGate {
    /// `out = a ^ b ^ k`
    Xor { k: bool, out: u32, a: u32, b: u32, cls: Vec<u32> },
    /// `out = a ^ k`
    Buf { k: bool, out: u32, a: u32, cls: Vec<u32> },
    /// `out = a & b` as literals: a negative number is a negated variable
    And { out: i32, a: i32, b: i32, cls: Vec<u32> },
    /// `out` = bit `a + 2b + 4c` of the table `tt`
    Lut { tt: u8, out: u32, a: u32, b: u32, c: u32, cls: Vec<u32> },
    /// `out` = bit `a + 2b + 4c + 8d` of the table `tt`
    Lut4 { tt: u16, out: u32, a: u32, b: u32, c: u32, d: u32, cls: Vec<u32> },
}

/// An ESIM certificate: the formula is a circuit with few inputs and no
/// input pattern passes every check clause.  Text form (clause indices from
/// 1 in file order):
///
/// ```text
/// esim 1 <nv> <inputs> <constants> <gates> <checks>
/// k <literal> <clause>                  a constant and the clause that forces it
/// i <variable> ...                      inputs
/// g u <table> <out> <a> <b> <c> <d> <clause> ...
///                                       out = bit a + 2b + 4c + 8d of the table
/// g t <table> <out> <a> <b> <c> <clause> ...
///                                       out = bit a + 2b + 4c of the table
/// g x <k> <out> <a> <b> <clause> ...    out = a xor b xor k
/// g b <k> <out> <a> <clause> ...        out = a xor k
/// g a <out> <a> <b> <clause> ...        out = a and b, as literals
/// t <clause> ...                        checks
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EsimCert {
    pub nv: usize,
    /// (literal true in every model, clause that forces it), in propagation order
    pub consts: Vec<(i32, u32)>,
    pub inputs: Vec<u32>,
    pub gates: Vec<EsimGate>,
    pub checks: Vec<u32>,
}

impl EsimCert {
    pub fn write<W: Write>(&self, w: &mut W) -> std::io::Result<()> {
        writeln!(w, "esim 1 {} {} {} {} {}", self.nv, self.inputs.len(), self.consts.len(), self.gates.len(), self.checks.len())?;
        for &(l, c) in &self.consts {
            writeln!(w, "k {} {}", l, c)?;
        }
        for chunk in self.inputs.chunks(16) {
            write!(w, "i")?;
            for v in chunk {
                write!(w, " {}", v)?;
            }
            writeln!(w)?;
        }
        for g in &self.gates {
            let cls = match g {
                EsimGate::Xor { k, out, a, b, cls } => {
                    write!(w, "g x {} {} {} {}", *k as u8, out, a, b)?;
                    cls
                }
                EsimGate::Buf { k, out, a, cls } => {
                    write!(w, "g b {} {} {}", *k as u8, out, a)?;
                    cls
                }
                EsimGate::And { out, a, b, cls } => {
                    write!(w, "g a {} {} {}", out, a, b)?;
                    cls
                }
                EsimGate::Lut { tt, out, a, b, c, cls } => {
                    write!(w, "g t {} {} {} {} {}", tt, out, a, b, c)?;
                    cls
                }
                EsimGate::Lut4 { tt, out, a, b, c, d, cls } => {
                    write!(w, "g u {} {} {} {} {} {}", tt, out, a, b, c, d)?;
                    cls
                }
            };
            for c in cls {
                write!(w, " {}", c)?;
            }
            writeln!(w)?;
        }
        for chunk in self.checks.chunks(16) {
            write!(w, "t")?;
            for c in chunk {
                write!(w, " {}", c)?;
            }
            writeln!(w)?;
        }
        Ok(())
    }

    /// The checker's tests that do not need the sweep, in the same order:
    /// each constant is forced by its clause, each gate is justified by its
    /// clauses under every assignment of its arguments and reads only
    /// variables that have a value by then, and each check clause is over
    /// such variables.  The solver runs this on its own certificate before
    /// it answers; the verified checker is `esim_check`.
    pub fn check_static(&self, clauses: &[Vec<i32>]) -> Result<(), String> {
        let clause = |idx: u32| -> Result<&Vec<i32>, String> {
            if idx == 0 || idx as usize > clauses.len() {
                Err(format!("clause index {} out of range", idx))
            } else {
                Ok(&clauses[idx as usize - 1])
            }
        };
        let mut cv: Vec<Option<bool>> = vec![None; self.nv + 1];
        let lit_false = |cv: &Vec<Option<bool>>, m: i32| -> bool {
            matches!(cv.get(m.unsigned_abs() as usize), Some(Some(b)) if *b != (m > 0))
        };
        for &(l, ci) in &self.consts {
            let v = l.unsigned_abs() as usize;
            if l == 0 || v > self.nv {
                return Err(format!("constant {} is not a literal up to {}", l, self.nv));
            }
            if !clause(ci)?.iter().all(|&m| m == l || lit_false(&cv, m)) {
                return Err(format!("clause {} does not force the constant {}", ci, l));
            }
            cv[v] = Some(l > 0);
        }
        let mut has: Vec<bool> = cv.iter().map(|o| o.is_some()).collect();
        for &v in &self.inputs {
            if v as usize > self.nv {
                return Err(format!("input {} is beyond {}", v, self.nv));
            }
            has[v as usize] = true;
        }
        for (gi, g) in self.gates.iter().enumerate() {
            // every gate as a table over (a, b, c, d), the short forms with
            // the unused arguments repeating a, as the checker reads them
            let table = |f: &dyn Fn(bool, bool, bool, bool) -> bool| -> u16 {
                (0..16u16).filter(|&i| f(i & 1 == 1, i & 2 == 2, i & 4 == 4, i & 8 == 8)).fold(0, |t, i| t | 1 << i)
            };
            let (out, args, tt, cls): (u32, [u32; 4], u16, &Vec<u32>) = match g {
                EsimGate::Xor { k, out, a, b, cls } => (*out, [*a, *b, *a, *a], table(&|x, y, _, _| x ^ y ^ *k), cls),
                EsimGate::Buf { k, out, a, cls } => (*out, [*a, *a, *a, *a], table(&|x, _, _, _| x ^ *k), cls),
                EsimGate::And { out, a, b, cls } => {
                    let (no, na, nb) = (*out < 0, *a < 0, *b < 0);
                    let a = a.unsigned_abs();
                    (out.unsigned_abs(), [a, b.unsigned_abs(), a, a], table(&|x, y, _, _| ((x ^ na) & (y ^ nb)) ^ no), cls)
                }
                EsimGate::Lut { tt, out, a, b, c, cls } => (*out, [*a, *b, *c, *a], *tt as u16 | (*tt as u16) << 8, cls),
                EsimGate::Lut4 { tt, out, a, b, c, d, cls } => (*out, [*a, *b, *c, *d], *tt, cls),
            };
            let known = |v: u32| has.get(v as usize).copied().unwrap_or(false);
            if out as usize > self.nv || !args.iter().all(|&v| known(v)) {
                return Err(format!("gate {} reads a variable with no value yet, or writes beyond {}", gi + 1, self.nv));
            }
            for i in 0..16u16 {
                let vals = [i & 1 == 1, i & 2 == 2, i & 4 == 4, i & 8 == 8];
                let want = tt >> i & 1 == 1;
                let mut justified = false;
                for &ci in cls {
                    let ok = clause(ci)?.iter().all(|&m| {
                        let (v, pos) = (m.unsigned_abs(), m > 0);
                        (v == out && pos == want)
                            || match args.iter().position(|&x| x == v) {
                                Some(j) => pos != vals[j],
                                None => lit_false(&cv, m),
                            }
                    });
                    if ok {
                        justified = true;
                        break;
                    }
                }
                if !justified {
                    return Err(format!("gate {}: no clause forces its output when its arguments are {:?}", gi + 1, vals));
                }
            }
            has[out as usize] = true;
        }
        for &ci in &self.checks {
            if !clause(ci)?.iter().all(|&m| m != 0 && has.get(m.unsigned_abs() as usize).copied().unwrap_or(false)) {
                return Err(format!("check clause {} has a variable with no value", ci));
            }
        }
        Ok(())
    }
}

/// A relation the clauses imply.  `Xor`: v[0] ^ ... ^ v[n-1] = rhs, n = 2..4.
/// `And`: lit(out) = lit(a) & lit(b).  `Cell`: over v[..n] (n <= 5), each
/// position in the mask `def` is a function of the others, and `tt[p]` is
/// its table: bit m is its value when the j-th other variable (in position
/// order) has bit j of m.
#[derive(Clone, Debug)]
enum Rel {
    Xor { v: [u32; 4], n: u8, rhs: bool },
    And { out: i32, a: i32, b: i32 },
    Cell { v: [u32; 5], n: u8, def: u8, tt: [u16; 5] },
}

/// One step of the evaluation order, over dense signal indices.
#[derive(Clone, Copy, Debug)]
enum Step {
    Xor3 { out: u32, a: u32, b: u32, k: u64 },
    Xor2 { out: u32, a: u32, k: u64 },
    And { out: u32, a: u32, ka: u64, b: u32, kb: u64, ko: u64 },
    /// `out = a ^ b ^ c ^ k`
    Xor4 { out: u32, a: u32, b: u32, c: u32, k: u64 },
    /// `out` = entry `a + 2b + 4c` of a table, by a tree of selections:
    /// `e` is [t0, t0 ^ t1, t2, t2 ^ t3, t4, t4 ^ t5, t6, t6 ^ t7] for the
    /// table's entries t as all-zero or all-one words.
    Lut { out: u32, a: u32, b: u32, c: u32, e: [u64; 8] },
    /// `out` = entry `a + 2b + 4c + 8d` of a table: `d` chooses between the
    /// two halves, each evaluated as `Lut` from `luts[t]`.
    Lut4 { out: u32, a: u32, b: u32, c: u32, d: u32, t: u32 },
}

/// A constraint on the signals; `mask &=` the words where it holds.
#[derive(Clone, Debug)]
enum Check {
    Lit { s: u32, k: u64 },
    Clause(Vec<(u32, u64)>),
    Xor3 { a: u32, b: u32, c: u32, k: u64 },
    Xor2 { a: u32, b: u32, k: u64 },
    And { out: u32, ko: u64, a: u32, ka: u64, b: u32, kb: u64 },
}

fn key2(a: i32, b: i32) -> u64 {
    let (x, y) = if a <= b { (a, b) } else { (b, a) };
    ((x as u32 as u64) << 32) | (y as u32 as u64)
}

/// Unit propagation to a fixed point: 1 or -1 for a variable every model
/// makes true or false, 0 for the others; and the trail, each literal with
/// the 1-based index of the clause that forced it.  `None` when a clause
/// ends up with every literal false.
fn unit_consequences(nvars: usize, clauses: &[Vec<i32>]) -> Option<(Vec<i8>, Vec<(i32, u32)>)> {
    let mut val = vec![0i8; nvars + 1];
    let mut trail: Vec<(i32, u32)> = Vec::new();
    let mut queue: Vec<(i32, u32)> = clauses.iter().enumerate().filter(|(_, c)| c.len() == 1).map(|(ci, c)| (c[0], ci as u32 + 1)).collect();
    if queue.is_empty() {
        return Some((val, trail));
    }
    // occurrences of each literal, flat: start[i]..start[i + 1] indexes `at`
    let ix = |l: i32| l.unsigned_abs() as usize * 2 + (l < 0) as usize;
    let mut start = vec![0u32; 2 * nvars + 3];
    for c in clauses {
        for &l in c {
            start[ix(l) + 1] += 1;
        }
    }
    for i in 1..start.len() {
        start[i] += start[i - 1];
    }
    let mut fill = start.clone();
    let mut at = vec![0u32; *start.last().unwrap() as usize];
    for (ci, c) in clauses.iter().enumerate() {
        for &l in c {
            at[fill[ix(l)] as usize] = ci as u32;
            fill[ix(l)] += 1;
        }
    }
    let mut qi = 0;
    while qi < queue.len() {
        let (l, reason) = queue[qi];
        qi += 1;
        let v = l.unsigned_abs() as usize;
        let want: i8 = if l > 0 { 1 } else { -1 };
        if val[v] == want {
            continue;
        }
        if val[v] == -want {
            return None;
        }
        val[v] = want;
        trail.push((l, reason));
        // the clauses in which a literal just became false
        let f = ix(-l);
        for &ci in &at[start[f] as usize..start[f + 1] as usize] {
            let (mut open, mut last, mut sat) = (0, 0, false);
            for &m in &clauses[ci as usize] {
                let mv = val[m.unsigned_abs() as usize];
                if mv == 0 {
                    open += 1;
                    last = m;
                } else if (mv > 0) == (m > 0) {
                    sat = true;
                    break;
                }
            }
            if sat {
                continue;
            }
            match open {
                0 => return None,
                1 => queue.push((last, ci + 1)),
                _ => {}
            }
        }
    }
    Some((val, trail))
}

const LOW: [u64; 6] = [0xAAAA_AAAA_AAAA_AAAA, 0xCCCC_CCCC_CCCC_CCCC, 0xF0F0_F0F0_F0F0_F0F0,
                       0xFF00_FF00_FF00_FF00, 0xFFFF_0000_FFFF_0000, 0xFFFF_FFFF_0000_0000];

fn rel_vars(r: &Rel) -> ([u32; 5], usize) {
    match r {
        Rel::Xor { v, n, .. } => ([v[0], v[1], v[2], v[3], 0], *n as usize),
        Rel::Cell { v, n, .. } => (*v, *n as usize),
        Rel::And { out, a, b } => ([out.unsigned_abs(), a.unsigned_abs(), b.unsigned_abs(), 0, 0], 3),
    }
}

fn can_define(r: &Rel, v: u32) -> bool {
    match r {
        Rel::Xor { .. } => true,
        Rel::And { out, .. } => out.unsigned_abs() == v,
        Rel::Cell { v: vs, n, def, .. } => vs[..*n as usize].iter().position(|&x| x == v).is_some_and(|p| def >> p & 1 == 1),
    }
}

/// The assignment of a cell's `n` variables (as a position mask) in which
/// position `p` has `xp` and the others, in position order, the bits of `m`.
fn cell_assignment(n: usize, p: usize, m: u16, xp: bool) -> u8 {
    let mut asg = (xp as u8) << p;
    let mut j = 0;
    for q in 0..n {
        if q != p {
            asg |= ((m >> j & 1) as u8) << q;
            j += 1;
        }
    }
    asg
}

/// The table of position `p` of a cell as a function of the others, from
/// clauses given as (positive, negative) position masks; `None` when under
/// some assignment of the others no clause forces it.  A clause forces it
/// when it has the variable and every other literal of it is false.
fn cell_table(n: usize, cls: &[(u8, u8)], p: usize) -> Option<u16> {
    let bp = 1u8 << p;
    let mut tt = 0u16;
    for m in 0..(1u16 << (n - 1)) {
        let asg = cell_assignment(n, p, m, false);
        let mut forced: Option<bool> = None;
        for &(pos, neg) in cls {
            if (pos | neg) & bp == 0 || pos & !bp & asg != 0 || neg & !bp & !asg != 0 {
                continue;
            }
            forced = Some(pos & bp != 0);
            break;
        }
        match forced {
            None => return None,
            Some(true) => tt |= 1 << m,
            Some(false) => {}
        }
    }
    Some(tt)
}

/// Whether every assignment in which position `p` has its table's value
/// satisfies the clause (pos, neg): then the gate implies the clause.
fn cell_implies(n: usize, p: usize, tt: u16, pos: u8, neg: u8) -> bool {
    (0..(1u16 << (n - 1))).all(|m| {
        let asg = cell_assignment(n, p, m, tt >> m & 1 == 1);
        pos & asg != 0 || neg & !asg != 0
    })
}

/// A table over k <= 4 arguments as a table over (a, b, c, d), the missing
/// arguments repeating a: entry a + 2b + 4c + 8d is entry (the first k bits).
fn pad_table(tt: u16, k: usize) -> u16 {
    (0..16u16).filter(|&i| tt >> (i & ((1 << k) - 1)) & 1 == 1).fold(0, |t, i| t | 1 << i)
}

/// A cell gate: the variable at position `p` from the others, as
/// (out, [a, b, c, d], table over (a, b, c, d), number of real arguments).
fn cell_gate(vs: &[u32; 5], n: usize, tt: &[u16; 5], p: usize) -> (u32, [u32; 4], u16, usize) {
    let others: Vec<u32> = (0..n).filter(|&q| q != p).map(|q| vs[q]).collect();
    let a = others.first().copied().unwrap_or(vs[p]);
    let at = |j: usize| others.get(j).copied().unwrap_or(a);
    (vs[p], [a, at(1), at(2), at(3)], pad_table(tt[p], others.len()), others.len())
}

/// The selection-tree words of a three-argument table (see `Step::Lut`).
fn lut_words(t8: u8) -> [u64; 8] {
    let t = |i: u8| if t8 >> i & 1 == 1 { !0u64 } else { 0 };
    [t(0), t(0) ^ t(1), t(2), t(2) ^ t(3), t(4), t(4) ^ t(5), t(6), t(6) ^ t(7)]
}

#[inline(always)]
fn lut3_word(e: &[u64; 8], a: u64, b: u64, c: u64) -> u64 {
    let m0 = e[0] ^ (a & e[1]);
    let m1 = e[2] ^ (a & e[3]);
    let m2 = e[4] ^ (a & e[5]);
    let m3 = e[6] ^ (a & e[7]);
    let n0 = m0 ^ (b & (m0 ^ m1));
    let n1 = m2 ^ (b & (m2 ^ m3));
    n0 ^ (c & (n0 ^ n1))
}

/// The (positive, negative) position masks of a clause over a cell's variables.
fn cell_masks(vs: &[u32], c: &[i32]) -> (u8, u8) {
    let (mut pos, mut neg) = (0u8, 0u8);
    for &l in c {
        if let Some(q) = vs.iter().position(|&x| x == l.unsigned_abs()) {
            if l > 0 { pos |= 1 << q } else { neg |= 1 << q }
        }
    }
    (pos, neg)
}

/// Which relation defines which variable, in evaluation order, and the
/// relations left over as constraints.
struct Orientation {
    order: Vec<(u32, u32)>,
    checks_rel: Vec<u32>,
    defined: Vec<bool>,
}

/// Orientation by peeling.  A relation can define one of its variables: any
/// of them for an XOR, the output for an AND/OR.  If such a variable occurs
/// in no other remaining relation, that relation defines it and is removed;
/// it is evaluated after everything still remaining.  In a circuit there is
/// always such a pair (the last gate in topological order), whatever the
/// variables are called.  When none is left but relations remain, one of
/// them becomes a constraint and peeling goes on: the one whose removal
/// frees the most variables to be defined.  The variables no relation
/// defines are the inputs.
fn orient(nvars: usize, rels: &[Rel]) -> Orientation {
    let mut occ: Vec<Vec<u32>> = vec![Vec::new(); nvars + 1];
    for (ri, r) in rels.iter().enumerate() {
        let (vs, n) = rel_vars(r);
        for &x in &vs[..n] {
            occ[x as usize].push(ri as u32);
        }
    }
    let mut deg: Vec<u32> = occ.iter().map(|o| o.len() as u32).collect();
    let mut gone = vec![false; rels.len()];
    let mut defined = vec![false; nvars + 1];
    let mut peeled: Vec<(u32, u32)> = Vec::new(); // (variable, relation that defines it), last evaluated first
    let mut checks_rel: Vec<u32> = Vec::new();
    let mut queue: Vec<u32> = (1..=nvars as u32).filter(|&v| deg[v as usize] == 1).collect();
    let mut remaining = rels.len();
    let mut next_stuck = 0usize;
    // Choosing well which relation to give up costs a pass over the
    // remaining ones; past this many relation visits the next one is taken.
    let mut budget: usize = 20_000_000;
    while remaining > 0 {
        while let Some(v) = queue.pop() {
            if deg[v as usize] != 1 || defined[v as usize] {
                continue;
            }
            let Some(&ri) = occ[v as usize].iter().find(|&&ri| !gone[ri as usize]) else { continue };
            if !can_define(&rels[ri as usize], v) {
                continue;
            }
            gone[ri as usize] = true;
            remaining -= 1;
            defined[v as usize] = true;
            peeled.push((v, ri));
            let (vs, n) = rel_vars(&rels[ri as usize]);
            for &x in &vs[..n] {
                deg[x as usize] -= 1;
                if deg[x as usize] == 1 {
                    queue.push(x);
                }
            }
        }
        if remaining == 0 {
            break;
        }
        // stuck: a relation becomes a constraint
        while next_stuck < rels.len() && gone[next_stuck] {
            next_stuck += 1;
        }
        if next_stuck == rels.len() {
            break;
        }
        let mut pick = next_stuck;
        if budget >= remaining {
            budget -= remaining;
            // the relation whose removal leaves the most variables with one
            // relation that can define them
            let mut best = 0usize;
            for ri in next_stuck..rels.len() {
                if gone[ri] {
                    continue;
                }
                let (vs, n) = rel_vars(&rels[ri]);
                let score = vs[..n].iter().filter(|&&x| {
                    deg[x as usize] == 2 && !defined[x as usize]
                        && occ[x as usize].iter().any(|&o| o as usize != ri && !gone[o as usize] && can_define(&rels[o as usize], x))
                }).count();
                if score > best {
                    best = score;
                    pick = ri;
                }
            }
        }
        gone[pick] = true;
        remaining -= 1;
        checks_rel.push(pick as u32);
        let (vs, n) = rel_vars(&rels[pick]);
        for &x in &vs[..n] {
            deg[x as usize] -= 1;
            if deg[x as usize] == 1 {
                queue.push(x);
            }
        }
    }
    Orientation { order: peeled.into_iter().rev().collect(), checks_rel, defined }
}

/// The relations with the constants substituted (`fixed[v]` is 1, -1 or 0
/// for true, false, free), each with the clauses of the gate it came from,
/// and the clauses that are left as plain constraints.  A relation the
/// constants satisfy is dropped.
fn substitute(rels: &[Rel], rel_cls: &[Vec<u32>], fixed: &[i8]) -> (Vec<Rel>, Vec<Vec<u32>>, Vec<u32>) {
    let val = |v: u32| fixed[v as usize];
    let lit = |l: i32| -> Option<bool> {
        match val(l.unsigned_abs()) {
            0 => None,
            f => Some((f > 0) == (l > 0)),
        }
    };
    let mut out_rels = Vec::with_capacity(rels.len());
    let mut out_cls = Vec::with_capacity(rels.len());
    let mut plain: Vec<u32> = Vec::new();
    for (r, cls) in rels.iter().zip(rel_cls) {
        match r {
            Rel::Xor { v, n, rhs } => {
                let mut free = [0u32; 4];
                let mut k = 0usize;
                let mut rhs = *rhs;
                for &x in &v[..*n as usize] {
                    match val(x) {
                        0 => {
                            free[k] = x;
                            k += 1;
                        }
                        f => rhs ^= f > 0,
                    }
                }
                match k {
                    0 => {}
                    1 => plain.extend_from_slice(cls), // unit propagation leaves none of these
                    _ => {
                        out_rels.push(Rel::Xor { v: free, n: k as u8, rhs });
                        out_cls.push(cls.clone());
                    }
                }
            }
            Rel::And { out, a, b } => match (lit(*out), lit(*a), lit(*b)) {
                (None, None, None) => {
                    out_rels.push(r.clone());
                    out_cls.push(cls.clone());
                }
                // an input known false, or everything known: the clauses hold
                (_, Some(false), _) | (_, _, Some(false)) | (Some(_), Some(true), Some(true)) => {}
                // an input known true: the output is the other input
                (None, Some(true), None) | (None, None, Some(true)) => {
                    let other = if lit(*a).is_some() { *b } else { *a };
                    out_rels.push(Rel::Xor { v: [out.unsigned_abs(), other.unsigned_abs(), 0, 0], n: 2, rhs: (*out < 0) != (other < 0) });
                    out_cls.push(cls.clone());
                }
                // the output known false: not both inputs, the gate's first clause
                (Some(false), None, None) => plain.push(cls[0]),
                // unit propagation leaves none of the rest
                _ => plain.extend_from_slice(cls),
            },
            // a cell with a constant among its variables: its clauses are constraints
            Rel::Cell { v, n, .. } => {
                if v[..*n as usize].iter().any(|&x| val(x) != 0) {
                    plain.extend_from_slice(cls);
                } else {
                    out_rels.push(r.clone());
                    out_cls.push(cls.clone());
                }
            }
        }
    }
    (out_rels, out_cls, plain)
}

pub fn solve(nvars: usize, clauses: &[Vec<i32>], opt: &SimOptions) -> Sim {
    let t0 = Instant::now();
    let na = |s: &str| Sim::NotApplicable(s.to_string());
    // ---- gates from clauses
    let mut bin: HashMap<u64, u32> = HashMap::new(); // a binary clause, by its literals, with its index
    let mut tern: HashMap<[u32; 3], Vec<u32>> = HashMap::new();
    let mut quad: HashMap<[u32; 4], Vec<u32>> = HashMap::new();
    let mut pair: HashMap<[u32; 2], Vec<u32>> = HashMap::new();
    let mut occurs = vec![false; nvars + 1];
    for (ci, c) in clauses.iter().enumerate() {
        for &l in c {
            let v = l.unsigned_abs() as usize;
            if v == 0 || v > nvars {
                return na("a literal outside the declared variables");
            }
            occurs[v] = true;
        }
        match c.len() {
            1 => {}
            2 => {
                if c[0].unsigned_abs() == c[1].unsigned_abs() {
                    continue; // (x | x) or a tautology: left as a constraint
                }
                bin.entry(key2(c[0], c[1])).or_insert(ci as u32);
                let mut vs = [c[0].unsigned_abs(), c[1].unsigned_abs()];
                vs.sort_unstable();
                pair.entry(vs).or_default().push(ci as u32);
            }
            3 => {
                let mut vs = [c[0].unsigned_abs(), c[1].unsigned_abs(), c[2].unsigned_abs()];
                vs.sort_unstable();
                if vs[0] != vs[1] && vs[1] != vs[2] {
                    tern.entry(vs).or_default().push(ci as u32);
                }
            }
            4 => {
                let mut vs = [c[0].unsigned_abs(), c[1].unsigned_abs(), c[2].unsigned_abs(), c[3].unsigned_abs()];
                vs.sort_unstable();
                if vs[0] != vs[1] && vs[1] != vs[2] && vs[2] != vs[3] {
                    quad.entry(vs).or_default().push(ci as u32);
                }
            }
            _ => {} // not part of a gate this tactic reads: a constraint
        }
    }
    let Some((fixed, trail)) = unit_consequences(nvars, clauses) else {
        return na("unit propagation refutes the formula");
    };
    let mut used = vec![false; clauses.len()];
    let mut rels: Vec<Rel> = Vec::new();
    // the 1-based indices of the clauses each relation was read from
    let mut rel_cls: Vec<Vec<u32>> = Vec::new();
    let negs = |ci: u32| clauses[ci as usize].iter().filter(|&&l| l < 0).count();
    // complete XORs on three variables: four distinct clauses of one parity
    let mut tkeys: Vec<&[u32; 3]> = tern.keys().collect();
    tkeys.sort();
    for vs in tkeys {
        let cs = &tern[vs];
        for q in 0..2usize {
            let mut seen: Vec<Vec<i32>> = Vec::new();
            let mut ids: Vec<u32> = Vec::new();
            for &ci in cs.iter().filter(|&&ci| negs(ci) % 2 == q) {
                let mut c = clauses[ci as usize].clone();
                c.sort_unstable();
                if !seen.contains(&c) {
                    seen.push(c);
                    ids.push(ci);
                }
            }
            // Three of the four clauses, and the fourth subsumed by a clause
            // of two of its literals: the XOR still follows.  The shorter
            // clause says more than the XOR does, so it stays a constraint.
            let mut cover: Option<u32> = None;
            if ids.len() == 3 {
                for m in 0..8u32 {
                    if m.count_ones() as usize % 2 != q {
                        continue;
                    }
                    let mut miss: Vec<i32> = (0..3).map(|i| if m >> i & 1 == 1 { -(vs[i] as i32) } else { vs[i] as i32 }).collect();
                    miss.sort_unstable();
                    if seen.contains(&miss) {
                        continue;
                    }
                    cover = [(0, 1), (0, 2), (1, 2)].iter().find_map(|&(i, j)| bin.get(&key2(miss[i], miss[j])).copied());
                }
            }
            if ids.len() == 4 || cover.is_some() {
                // the forbidden assignments have (true variables) = q mod 2, so the XOR is 1 - q
                rels.push(Rel::Xor { v: [vs[0], vs[1], vs[2], 0], n: 3, rhs: q == 0 });
                rel_cls.push(ids.iter().map(|&ci| ci + 1).chain(cover.map(|ci| ci + 1)).collect());
                for &ci in cs.iter().filter(|&&ci| negs(ci) % 2 == q) {
                    used[ci as usize] = true;
                }
            }
        }
    }
    // complete XORs on four variables: eight distinct clauses of one parity
    let mut qkeys: Vec<&[u32; 4]> = quad.keys().collect();
    qkeys.sort();
    for vs in qkeys {
        let cs = &quad[vs];
        for q in 0..2usize {
            let mut seen: Vec<Vec<i32>> = Vec::new();
            let mut ids: Vec<u32> = Vec::new();
            for &ci in cs.iter().filter(|&&ci| negs(ci) % 2 == q) {
                let mut c = clauses[ci as usize].clone();
                c.sort_unstable();
                if !seen.contains(&c) {
                    seen.push(c);
                    ids.push(ci);
                }
            }
            if ids.len() == 8 {
                rels.push(Rel::Xor { v: *vs, n: 4, rhs: q == 0 });
                rel_cls.push(ids.iter().map(|&ci| ci + 1).collect());
                for &ci in &ids {
                    used[ci as usize] = true;
                }
            }
        }
    }
    let n_xor3 = rels.len();
    // AND/OR gates: (x | -a | -b), (-x | a), (-x | b), x and a, b literals
    let mut n_and = 0usize;
    let mut bin_used: HashSet<u64> = HashSet::new();
    for (ci, c) in clauses.iter().enumerate() {
        if c.len() != 3 || used[ci] {
            continue;
        }
        for i in 0..3 {
            let (x, l1, l2) = (c[i], c[(i + 1) % 3], c[(i + 2) % 3]);
            if x.unsigned_abs() == l1.unsigned_abs() || x.unsigned_abs() == l2.unsigned_abs() || l1.unsigned_abs() == l2.unsigned_abs() {
                continue;
            }
            if let (Some(&b1), Some(&b2)) = (bin.get(&key2(-x, -l1)), bin.get(&key2(-x, -l2))) {
                rels.push(Rel::And { out: x, a: -l1, b: -l2 });
                rel_cls.push(vec![ci as u32 + 1, b1 + 1, b2 + 1]);
                used[ci] = true;
                bin_used.insert(key2(-x, -l1));
                bin_used.insert(key2(-x, -l2));
                n_and += 1;
                break;
            }
        }
    }
    // equivalences: (a | -b), (-a | b) is a ^ b = 0; (a | b), (-a | -b) is a ^ b = 1
    let mut n_xor2 = 0usize;
    let mut pkeys: Vec<&[u32; 2]> = pair.keys().collect();
    pkeys.sort();
    for vs in pkeys {
        let (a, b) = (vs[0] as i32, vs[1] as i32);
        if let (Some(&c1), Some(&c2)) = (bin.get(&key2(a, -b)), bin.get(&key2(-a, b))) {
            rels.push(Rel::Xor { v: [vs[0], vs[1], 0, 0], n: 2, rhs: false });
            rel_cls.push(vec![c1 + 1, c2 + 1]);
            bin_used.insert(key2(a, -b));
            bin_used.insert(key2(-a, b));
            n_xor2 += 1;
        }
        if let (Some(&c1), Some(&c2)) = (bin.get(&key2(a, b)), bin.get(&key2(-a, -b))) {
            rels.push(Rel::Xor { v: [vs[0], vs[1], 0, 0], n: 2, rhs: true });
            rel_cls.push(vec![c1 + 1, c2 + 1]);
            bin_used.insert(key2(a, b));
            bin_used.insert(key2(-a, -b));
            n_xor2 += 1;
        }
    }
    for (ci, c) in clauses.iter().enumerate() {
        if c.len() == 2 && c[0].unsigned_abs() != c[1].unsigned_abs() && bin_used.contains(&key2(c[0], c[1])) {
            used[ci] = true;
        }
    }
    // cells: from the clauses no gate took, sets of at most four variables
    // over which some variable is a function of the others.  Candidates are
    // the variable sets of those clauses and the unions of two that share a
    // variable; smaller sets first, and a clause goes to one cell at most.
    let mut n_cell = 0usize;
    {
        let mut byset: HashMap<Vec<u32>, Vec<u32>> = HashMap::new();
        for (ci, c) in clauses.iter().enumerate() {
            if used[ci] || c.len() < 2 || c.len() > 5 {
                continue;
            }
            let mut vs: Vec<u32> = c.iter().map(|l| l.unsigned_abs()).collect();
            vs.sort_unstable();
            if vs.windows(2).any(|w| w[0] == w[1]) {
                continue;
            }
            byset.entry(vs).or_default().push(ci as u32);
        }
        let mut keys: Vec<Vec<u32>> = byset.keys().cloned().collect();
        keys.sort();
        let mut sets_of: Vec<Vec<u32>> = vec![Vec::new(); nvars + 1];
        for (ki, k) in keys.iter().enumerate() {
            for &v in k {
                sets_of[v as usize].push(ki as u32);
            }
        }
        let mut cands: HashSet<Vec<u32>> = HashSet::new();
        let union = |x: &Vec<u32>, y: &Vec<u32>| -> Vec<u32> {
            let mut u = x.clone();
            for &v in y {
                if !u.contains(&v) {
                    u.push(v);
                }
            }
            u
        };
        'vars: for ks in &sets_of {
            for (i, &ki) in ks.iter().enumerate() {
                cands.insert(keys[ki as usize].clone());
                if ks.len() > 32 {
                    continue;
                }
                for (j, &kj) in ks.iter().enumerate().skip(i + 1) {
                    let u = union(&keys[ki as usize], &keys[kj as usize]);
                    if u.len() > 5 {
                        continue;
                    }
                    let mut su = u.clone();
                    su.sort_unstable();
                    cands.insert(su);
                    // a third set, for the five-variable cells (gates of four inputs)
                    if ks.len() <= 16 && u.len() < 5 {
                        for &kl in &ks[j + 1..] {
                            let mut w = union(&u, &keys[kl as usize]);
                            if w.len() <= 5 {
                                w.sort_unstable();
                                cands.insert(w);
                            }
                        }
                    }
                }
                if cands.len() > 4_000_000 {
                    break 'vars;
                }
            }
        }
        let mut cands: Vec<Vec<u32>> = cands.into_iter().collect();
        cands.sort_by(|x, y| x.len().cmp(&y.len()).then_with(|| x.cmp(y)));
        let mut taken = vec![false; clauses.len()];
        for set in cands {
            let n = set.len();
            let mut ids: Vec<u32> = Vec::new();
            for sub in 1u8..(1 << n) {
                if sub.count_ones() < 2 {
                    continue;
                }
                let key: Vec<u32> = (0..n).filter(|&q| sub >> q & 1 == 1).map(|q| set[q]).collect();
                if let Some(cs) = byset.get(&key) {
                    ids.extend(cs.iter().copied().filter(|&ci| !taken[ci as usize]));
                }
            }
            if ids.is_empty() {
                continue;
            }
            let masks: Vec<(u8, u8)> = ids.iter().map(|&ci| cell_masks(&set, &clauses[ci as usize])).collect();
            let mut def = 0u8;
            let mut tt = [0u16; 5];
            for p in 0..n {
                if let Some(t) = cell_table(n, &masks, p) {
                    def |= 1 << p;
                    tt[p] = t;
                }
            }
            if def == 0 {
                continue;
            }
            let mut v = [0u32; 5];
            v[..n].copy_from_slice(&set);
            rels.push(Rel::Cell { v, n: n as u8, def, tt });
            rel_cls.push(ids.iter().map(|&ci| ci + 1).collect());
            for &ci in &ids {
                taken[ci as usize] = true;
                used[ci as usize] = true; // until orientation shows which ones the gate implies
            }
            n_cell += 1;
        }
    }
    if n_xor3 + n_and + n_cell == 0 {
        return na("no gates");
    }
    // ---- orientation: the gates as written, and with the constants substituted
    let count_inputs = |o: &Orientation| (1..=nvars).filter(|&v| occurs[v] && !o.defined[v] && fixed[v] == 0).count();
    let mut plan = orient(nvars, &rels);
    let mut plain_cls: Vec<u32> = Vec::new();
    let mut substituted = false;
    if !trail.is_empty() {
        let (sub_rels, sub_cls, sub_plain) = substitute(&rels, &rel_cls, &fixed);
        let sub_plan = orient(nvars, &sub_rels);
        // fewer inputs, and on a tie fewer relations and clauses left as constraints
        let as_written = (count_inputs(&plan), plan.checks_rel.len());
        let with_constants = (count_inputs(&sub_plan), sub_plan.checks_rel.len() + sub_plain.len());
        if with_constants <= as_written {
            rels = sub_rels;
            rel_cls = sub_cls;
            plan = sub_plan;
            plain_cls = sub_plain;
            substituted = true;
        }
    }
    let Orientation { order, checks_rel, defined } = plan;
    // a variable no relation defines is an input, unless unit propagation fixes it: a constant
    let undefined = |v: &u32| occurs[*v as usize] && !defined[*v as usize];
    let inputs: Vec<u32> = (1..=nvars as u32).filter(|v| undefined(v) && fixed[*v as usize] == 0).collect();
    let constants: Vec<(u32, bool)> = (1..=nvars as u32).filter(|v| undefined(v) && fixed[*v as usize] != 0)
        .map(|v| (v, fixed[v as usize] > 0)).collect();
    if inputs.len() > opt.max_inputs {
        return Sim::NotApplicable(format!("{} undefined variables, over the input limit of {}", inputs.len(), opt.max_inputs));
    }
    let n = inputs.len();
    // ---- dense signals, steps and checks
    let mut idx = vec![u32::MAX; nvars + 1];
    let mut nsig = 0u32;
    for v in 1..=nvars {
        if occurs[v] {
            idx[v] = nsig;
            nsig += 1;
        }
    }
    let sgn = |l: i32| if l < 0 { !0u64 } else { 0u64 };
    let sidx = |l: i32| idx[l.unsigned_abs() as usize];
    let mut steps: Vec<Step> = Vec::with_capacity(order.len());
    let mut luts: Vec<[u64; 8]> = Vec::new(); // the two halves of each four-argument table
    for &(v, ri) in &order {
        match &rels[ri as usize] {
            Rel::Xor { v: vs, n, rhs } => {
                let others: Vec<u32> = vs[..*n as usize].iter().copied().filter(|&x| x != v).collect();
                let k = if *rhs { !0u64 } else { 0 };
                match others.len() {
                    3 => steps.push(Step::Xor4 { out: idx[v as usize], a: idx[others[0] as usize], b: idx[others[1] as usize],
                                                 c: idx[others[2] as usize], k }),
                    2 => steps.push(Step::Xor3 { out: idx[v as usize], a: idx[others[0] as usize], b: idx[others[1] as usize], k }),
                    _ => steps.push(Step::Xor2 { out: idx[v as usize], a: idx[others[0] as usize], k }),
                }
            }
            Rel::And { out, a, b } => {
                steps.push(Step::And { out: sidx(*out), a: sidx(*a), ka: sgn(*a), b: sidx(*b), kb: sgn(*b), ko: sgn(*out) });
            }
            Rel::Cell { v: vs, n, tt, .. } => {
                let p = vs[..*n as usize].iter().position(|&x| x == v).unwrap();
                let (out, args, t16, k) = cell_gate(vs, *n as usize, tt, p);
                let (o, a, b, c, d) = (idx[out as usize], idx[args[0] as usize], idx[args[1] as usize], idx[args[2] as usize],
                                       idx[args[3] as usize]);
                if k <= 3 {
                    steps.push(Step::Lut { out: o, a, b, c, e: lut_words(t16 as u8) });
                } else {
                    luts.push(lut_words(t16 as u8));
                    luts.push(lut_words((t16 >> 8) as u8));
                    steps.push(Step::Lut4 { out: o, a, b, c, d, t: luts.len() as u32 - 2 });
                }
            }
        }
    }
    let mut checks: Vec<Check> = Vec::new();
    let mut check_cls: Vec<u32> = Vec::new(); // the clauses the checks test, for the certificate
    for (ci, c) in clauses.iter().enumerate() {
        if c.len() == 1 {
            // a unit on a constant holds by construction
            let v = c[0].unsigned_abs() as usize;
            if defined[v] || fixed[v] == 0 {
                checks.push(Check::Lit { s: sidx(c[0]), k: sgn(c[0]) });
                check_cls.push(ci as u32 + 1);
            }
        } else if !used[ci] {
            checks.push(Check::Clause(c.iter().map(|&l| (sidx(l), sgn(l))).collect()));
            check_cls.push(ci as u32 + 1);
        }
    }
    let clause_check = |ci: u32, checks: &mut Vec<Check>, check_cls: &mut Vec<u32>| {
        let c = &clauses[ci as usize - 1];
        checks.push(Check::Clause(c.iter().map(|&l| (sidx(l), sgn(l))).collect()));
        check_cls.push(ci);
    };
    for &ci in &plain_cls {
        clause_check(ci, &mut checks, &mut check_cls);
    }
    // a cell's clauses that say more than its gate stay constraints
    for &(v, ri) in &order {
        if let Rel::Cell { v: vs, n, tt, .. } = &rels[ri as usize] {
            let n = *n as usize;
            let p = vs[..n].iter().position(|&x| x == v).unwrap();
            for &ci in &rel_cls[ri as usize] {
                let (pos, neg) = cell_masks(&vs[..n], &clauses[ci as usize - 1]);
                if !cell_implies(n, p, tt[p], pos, neg) {
                    clause_check(ci, &mut checks, &mut check_cls);
                }
            }
        }
    }
    for &ri in &checks_rel {
        match &rels[ri as usize] {
            Rel::Xor { v: vs, n: 3, rhs } => {
                check_cls.extend_from_slice(&rel_cls[ri as usize]);
                let k = if *rhs { !0u64 } else { 0 };
                checks.push(Check::Xor3 { a: idx[vs[0] as usize], b: idx[vs[1] as usize], c: idx[vs[2] as usize], k });
            }
            Rel::Xor { v: vs, n: 2, rhs } => {
                check_cls.extend_from_slice(&rel_cls[ri as usize]);
                let k = if *rhs { !0u64 } else { 0 };
                checks.push(Check::Xor2 { a: idx[vs[0] as usize], b: idx[vs[1] as usize], k });
            }
            Rel::And { out, a, b } => {
                check_cls.extend_from_slice(&rel_cls[ri as usize]);
                checks.push(Check::And { out: sidx(*out), ko: sgn(*out), a: sidx(*a), ka: sgn(*a), b: sidx(*b), kb: sgn(*b) });
            }
            // an XOR on four variables or a cell: its clauses, one by one
            _ => {
                for &ci in &rel_cls[ri as usize] {
                    clause_check(ci, &mut checks, &mut check_cls);
                }
            }
        }
    }
    let mut stats = SimStats { xor_gates: n_xor3 + n_xor2, and_gates: n_and, cells: n_cell, constraints: checks.len(), inputs: n,
                               constants: constants.len(), substituted, patterns: 2f64.powi(n as i32), ..Default::default() };
    // ---- block geometry: 2^lw words a block, sized to keep the signals in cache
    let mut lw = 0usize;
    while lw < 10 && (nsig as usize) << (lw + 4) <= (1 << 20) && 6 + lw < n {
        lw += 1;
    }
    let w = 1usize << lw;
    let nblocks: u64 = if n > 6 + lw { 1u64 << (n - 6 - lw) } else { 1 };
    let valid: u64 = if n >= 6 { !0 } else { (1u64 << (1u32 << n)) - 1 };
    let work = nblocks as f64 * w as f64 * (steps.len() + checks.len()) as f64;
    if work > opt.max_work {
        return na("too many input patterns for the work limit");
    }
    let found = AtomicBool::new(false);
    let timed_out = AtomicBool::new(false);
    let answer = AtomicU64::new(0);
    let next = AtomicU64::new(0);
    let tested = AtomicU64::new(0);
    let threads = opt.threads.max(1);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            let (steps, checks, inputs, constants, idx, luts) = (&steps, &checks, &inputs, &constants, &idx, &luts);
            let (found, timed_out, answer, next, tested) = (&found, &timed_out, &answer, &next, &tested);
            let deadline = opt.deadline;
            sc.spawn(move || {
                let ns = nsig as usize;
                let mut sig = vec![0u64; ns * w];
                let mut mask = vec![0u64; w];
                for &(v, b) in constants.iter() {
                    let s = idx[v as usize] as usize;
                    sig[s * w..(s + 1) * w].fill(if b { !0 } else { 0 });
                }
                // the input bits that vary inside a block never change
                for (j, &v) in inputs.iter().enumerate().take(6 + lw) {
                    let s = idx[v as usize] as usize;
                    for x in 0..w {
                        sig[s * w + x] = if j < 6 { LOW[j] } else if (x >> (j - 6)) & 1 == 1 { !0 } else { 0 };
                    }
                }
                loop {
                    let blk = next.fetch_add(1, Ordering::Relaxed);
                    if blk >= nblocks || found.load(Ordering::Relaxed) || timed_out.load(Ordering::Relaxed) {
                        break;
                    }
                    if let Some(d) = deadline {
                        if blk & 0x3f == 0 && Instant::now() >= d {
                            timed_out.store(true, Ordering::Relaxed);
                            break;
                        }
                    }
                    for (j, &v) in inputs.iter().enumerate().skip(6 + lw) {
                        let val = if (blk >> (j - 6 - lw)) & 1 == 1 { !0u64 } else { 0 };
                        let s = idx[v as usize] as usize;
                        sig[s * w..(s + 1) * w].fill(val);
                    }
                    for st in steps.iter() {
                        match *st {
                            Step::Xor3 { out, a, b, k } => {
                                let (o, a, b) = (out as usize * w, a as usize * w, b as usize * w);
                                for x in 0..w {
                                    sig[o + x] = sig[a + x] ^ sig[b + x] ^ k;
                                }
                            }
                            Step::Xor2 { out, a, k } => {
                                let (o, a) = (out as usize * w, a as usize * w);
                                for x in 0..w {
                                    sig[o + x] = sig[a + x] ^ k;
                                }
                            }
                            Step::And { out, a, ka, b, kb, ko } => {
                                let (o, a, b) = (out as usize * w, a as usize * w, b as usize * w);
                                for x in 0..w {
                                    sig[o + x] = ((sig[a + x] ^ ka) & (sig[b + x] ^ kb)) ^ ko;
                                }
                            }
                            Step::Xor4 { out, a, b, c, k } => {
                                let (o, a, b, c) = (out as usize * w, a as usize * w, b as usize * w, c as usize * w);
                                for x in 0..w {
                                    sig[o + x] = sig[a + x] ^ sig[b + x] ^ sig[c + x] ^ k;
                                }
                            }
                            Step::Lut { out, a, b, c, e } => {
                                let (o, a, b, c) = (out as usize * w, a as usize * w, b as usize * w, c as usize * w);
                                for x in 0..w {
                                    sig[o + x] = lut3_word(&e, sig[a + x], sig[b + x], sig[c + x]);
                                }
                            }
                            Step::Lut4 { out, a, b, c, d, t } => {
                                let (e0, e1) = (&luts[t as usize], &luts[t as usize + 1]);
                                let (o, a, b, c, d) = (out as usize * w, a as usize * w, b as usize * w, c as usize * w, d as usize * w);
                                for x in 0..w {
                                    let (av, bv, cv) = (sig[a + x], sig[b + x], sig[c + x]);
                                    let f0 = lut3_word(e0, av, bv, cv);
                                    let f1 = lut3_word(e1, av, bv, cv);
                                    sig[o + x] = f0 ^ (sig[d + x] & (f0 ^ f1));
                                }
                            }
                        }
                    }
                    mask.fill(valid);
                    for ch in checks.iter() {
                        match ch {
                            Check::Lit { s, k } => {
                                let s = *s as usize * w;
                                for x in 0..w {
                                    mask[x] &= sig[s + x] ^ k;
                                }
                            }
                            Check::Clause(ls) => {
                                for x in 0..w {
                                    let mut any = 0u64;
                                    for &(s, k) in ls {
                                        any |= sig[s as usize * w + x] ^ k;
                                    }
                                    mask[x] &= any;
                                }
                            }
                            Check::Xor3 { a, b, c, k } => {
                                let (a, b, c) = (*a as usize * w, *b as usize * w, *c as usize * w);
                                for x in 0..w {
                                    mask[x] &= !(sig[a + x] ^ sig[b + x] ^ sig[c + x] ^ k);
                                }
                            }
                            Check::Xor2 { a, b, k } => {
                                let (a, b) = (*a as usize * w, *b as usize * w);
                                for x in 0..w {
                                    mask[x] &= !(sig[a + x] ^ sig[b + x] ^ k);
                                }
                            }
                            Check::And { out, ko, a, ka, b, kb } => {
                                let (o, a, b) = (*out as usize * w, *a as usize * w, *b as usize * w);
                                for x in 0..w {
                                    mask[x] &= !((sig[o + x] ^ ko) ^ ((sig[a + x] ^ ka) & (sig[b + x] ^ kb)));
                                }
                            }
                        }
                    }
                    if let Some(x) = mask.iter().position(|&m| m != 0) {
                        let pat = (blk << (6 + lw)) | ((x as u64) << 6) | mask[x].trailing_zeros() as u64;
                        answer.store(pat, Ordering::Relaxed);
                        found.store(true, Ordering::Relaxed);
                        break;
                    }
                    tested.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
    });
    stats.tested = (tested.load(Ordering::Relaxed) as f64 * (w as f64) * 64.0).min(stats.patterns);
    stats.seconds = t0.elapsed().as_secs_f64();
    if !found.load(Ordering::Relaxed) {
        if timed_out.load(Ordering::Relaxed) {
            return Sim::Timeout { stats };
        }
        let gates = order.iter().map(|&(v, ri)| {
            let cls = rel_cls[ri as usize].clone();
            match &rels[ri as usize] {
                Rel::Xor { v: vs, n, rhs } => {
                    let others: Vec<u32> = vs[..*n as usize].iter().copied().filter(|&x| x != v).collect();
                    match others.len() {
                        3 => EsimGate::Lut { tt: if *rhs { 105 } else { 150 }, out: v, a: others[0], b: others[1], c: others[2], cls },
                        2 => EsimGate::Xor { k: *rhs, out: v, a: others[0], b: others[1], cls },
                        _ => EsimGate::Buf { k: *rhs, out: v, a: others[0], cls },
                    }
                }
                Rel::And { out, a, b } => EsimGate::And { out: *out, a: *a, b: *b, cls },
                Rel::Cell { v: vs, n, tt, .. } => {
                    let p = vs[..*n as usize].iter().position(|&x| x == v).unwrap();
                    let (out, args, t16, k) = cell_gate(vs, *n as usize, tt, p);
                    if k <= 3 {
                        EsimGate::Lut { tt: t16 as u8, out, a: args[0], b: args[1], c: args[2], cls }
                    } else {
                        EsimGate::Lut4 { tt: t16, out, a: args[0], b: args[1], c: args[2], d: args[3], cls }
                    }
                }
            }
        }).collect();
        let cert = EsimCert { nv: nvars, consts: trail, inputs: inputs.clone(), gates, checks: check_cls };
        return Sim::Exhausted { stats, cert };
    }
    // ---- the model: one scalar evaluation of the circuit on the pattern found
    let pat = answer.load(Ordering::Relaxed);
    let mut val = vec![false; nvars + 1];
    for (j, &v) in inputs.iter().enumerate() {
        val[v as usize] = (pat >> j) & 1 == 1;
    }
    for &(v, b) in &constants {
        val[v as usize] = b;
    }
    let lit = |val: &Vec<bool>, l: i32| val[l.unsigned_abs() as usize] ^ (l < 0);
    for &(v, ri) in &order {
        val[v as usize] = match &rels[ri as usize] {
            Rel::Xor { v: vs, n, rhs } => vs[..*n as usize].iter().filter(|&&x| x != v).fold(*rhs, |acc, &x| acc ^ val[x as usize]),
            Rel::And { out, a, b } => (lit(&val, *a) & lit(&val, *b)) ^ (*out < 0),
            Rel::Cell { v: vs, n, tt, .. } => {
                let p = vs[..*n as usize].iter().position(|&x| x == v).unwrap();
                let (_, args, t16, _) = cell_gate(vs, *n as usize, tt, p);
                let i = (0..4).fold(0u16, |i, j| i | (val[args[j] as usize] as u16) << j);
                t16 >> i & 1 == 1
            }
        };
    }
    Sim::Sat { model: val[1..].to_vec(), stats }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hydra_star::model_satisfies;

    fn xor3(o: i32, a: i32, b: i32) -> Vec<Vec<i32>> {
        // o = a ^ b: the clauses forbid the four assignments with o ^ a ^ b = 1
        vec![vec![-o, a, b], vec![o, -a, b], vec![o, a, -b], vec![-o, -a, -b]]
    }
    fn and2(o: i32, a: i32, b: i32) -> Vec<Vec<i32>> {
        vec![vec![o, -a, -b], vec![-o, a], vec![-o, b]]
    }

    /// A 10-input circuit: t_i = x_i ^ x_{i+1}, u_i = t_i & x_{i+2}, pinned outputs.
    fn circuit(pins: &[(i32, bool)]) -> (usize, Vec<Vec<i32>>) {
        let n = 10;
        let mut cls = Vec::new();
        for i in 0..8 {
            let (x, y, z) = (i + 1, i + 2, i + 3);
            let (t, u) = (n + 1 + i, n + 9 + i);
            cls.extend(xor3(t, x, y));
            cls.extend(and2(u, t, z));
        }
        for &(v, b) in pins {
            cls.push(vec![if b { v } else { -v }]);
        }
        (26, cls)
    }

    #[test]
    fn finds_a_model_and_reports_exhaustion() {
        // u_0 = (x1 ^ x2) & x3 = 1 and t_3 = x4 ^ x5 = 1: satisfiable
        let (nv, cls) = circuit(&[(19, true), (14, true)]);
        match solve(nv, &cls, &SimOptions::default()) {
            Sim::Sat { model, stats } => {
                assert!(model_satisfies(&model, &cls));
                // u_0 = 1 fixes t_0 = 1 and x_3 = 1; with t_3 = 1 that leaves x1 ^ x2 = 1
                // and x4 ^ x5 = 1 on the nine free inputs: seven to enumerate
                assert!(stats.substituted);
                assert_eq!(stats.inputs, 7);
                assert_eq!((stats.xor_gates, stats.and_gates), (8, 8));
            }
            _ => panic!("expected SAT"),
        }
        // u_0 = 1 needs t_0 = 1; pinning t_0 = 0 as well is refuted by unit
        // propagation, which is the engine's to certify
        let (nv, cls) = circuit(&[(19, true), (11, false)]);
        assert!(matches!(solve(nv, &cls, &SimOptions::default()), Sim::NotApplicable(_)));
        // a contradiction unit propagation does not see: x1 ^ x2 = 1, x2 ^ x3 = 1
        // and, through one more gate w = x1 ^ x3, w = 1.  No pattern passes.
        let (_, mut cls) = circuit(&[(11, true), (12, true)]);
        cls.extend(xor3(27, 1, 3));
        cls.push(vec![27]);
        match solve(27, &cls, &SimOptions::default()) {
            Sim::Exhausted { cert, .. } => {
                // the certificate passes the static checks and survives its text form's writer
                assert_eq!(cert.check_static(&cls), Ok(()));
                assert_eq!(cert.inputs.len() + cert.gates.len() + cert.consts.len() >= 26, true);
                let mut text = Vec::new();
                cert.write(&mut text).unwrap();
                let text = String::from_utf8(text).unwrap();
                assert!(text.starts_with("esim 1 27 "));
                assert_eq!(text.lines().filter(|l| l.starts_with("g ")).count(), cert.gates.len());
                // a gate with a wrong function is rejected
                let mut bad = cert.clone();
                for g in bad.gates.iter_mut() {
                    if let EsimGate::Xor { k, .. } = g {
                        *k = !*k;
                        break;
                    }
                }
                assert!(bad.check_static(&cls).is_err());
                // and so is a constant its clause does not force
                let mut bad = cert.clone();
                bad.consts.push((1, 1));
                assert!(bad.check_static(&cls).is_err());
            }
            _ => panic!("expected exhaustion"),
        }
        // two threads agree
        let (nv, cls) = circuit(&[(26, true), (12, false)]);
        let opt = SimOptions { threads: 2, ..SimOptions::default() };
        assert!(matches!(solve(nv, &cls, &opt), Sim::Sat { .. }));
    }

    #[test]
    fn pinned_inputs_are_constants() {
        // pin six of the ten inputs: four are left to enumerate
        let pins: Vec<(i32, bool)> = (1..=6).map(|v| (v, v % 2 == 0)).collect();
        let (nv, cls) = circuit(&pins);
        match solve(nv, &cls, &SimOptions { max_inputs: 4, ..SimOptions::default() }) {
            Sim::Sat { model, stats } => {
                assert!(model_satisfies(&model, &cls));
                assert_eq!(stats.inputs, 4);
                assert!(stats.constants >= 6);
            }
            _ => panic!("expected SAT"),
        }
        // a circuit with nothing pinned has no constraint: any pattern is a model
        let (nv, cls) = circuit(&[]);
        match solve(nv, &cls, &SimOptions::default()) {
            Sim::Sat { model, .. } => assert!(model_satisfies(&model, &cls)),
            _ => panic!("expected SAT"),
        }
        // contradictory pins are left to the engine
        let (nv, cls) = circuit(&[(1, true), (1, false)]);
        assert!(matches!(solve(nv, &cls, &SimOptions::default()), Sim::NotApplicable(_)));
    }

    #[test]
    fn pinned_gates_are_definitions() {
        // x1 ^ x2 = 1, x2 ^ x3 = 1, x3 ^ x4 = 1 by pins on the gates' outputs:
        // x1 decides x2, x3 and x4, so seven of the ten inputs are left
        let (nv, cls) = circuit(&[(11, true), (12, true), (13, true)]);
        match solve(nv, &cls, &SimOptions { max_inputs: 7, ..SimOptions::default() }) {
            Sim::Sat { model, stats } => {
                assert!(model_satisfies(&model, &cls));
                assert!(stats.substituted);
                assert_eq!(stats.inputs, 7);
            }
            _ => panic!("expected SAT"),
        }
        // an AND with an input pinned true passes the other input on: u_7 = t_7 & x10
        // with x10 = 1 and u_7 = 0 forces t_7 = 0, that is x8 = x9
        let (nv, cls) = circuit(&[(10, true), (26, false)]);
        match solve(nv, &cls, &SimOptions::default()) {
            Sim::Sat { model, .. } => {
                assert!(model_satisfies(&model, &cls));
                assert_eq!(model[7], model[8]);
            }
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn an_xor_with_a_subsumed_clause_is_still_an_xor() {
        // t_0 = x1 ^ x2 with its clause (t_0 | x1 | -x2) replaced by (x1 | -x2):
        // the XOR follows, and the shorter clause is one more constraint
        let (nv, mut cls) = circuit(&[(19, true)]);
        let at = cls.iter().position(|c| *c == vec![11, 1, -2]).unwrap();
        cls[at] = vec![1, -2];
        match solve(nv, &cls, &SimOptions { max_inputs: 9, ..SimOptions::default() }) {
            Sim::Sat { model, stats } => {
                assert!(model_satisfies(&model, &cls));
                assert_eq!(stats.xor_gates, 8);
            }
            _ => panic!("expected SAT"),
        }
        // an unsatisfiable variant (x1 ^ x2 = 1, x2 ^ x3 = 1, x1 ^ x3 = 1): the certificate
        // cites the shorter clause for the XOR and passes the static checks
        let (nv, mut cls) = circuit(&[(11, true), (12, true)]);
        let at = cls.iter().position(|c| *c == vec![11, 1, -2]).unwrap();
        cls[at] = vec![1, -2];
        cls.extend(xor3(27, 1, 3));
        cls.push(vec![27]);
        let _ = nv;
        match solve(27, &cls, &SimOptions::default()) {
            Sim::Exhausted { cert, .. } => assert_eq!(cert.check_static(&cls), Ok(())),
            _ => panic!("expected exhaustion"),
        }
    }

    /// A parity-with-noise instance in the encoding of the SAT Competition
    /// "mdp" family: secret bits 1..=n, disagreements d_j = x_a ^ x_b ^ x_c ^ o_j
    /// as XORs on four variables, a counter of the d_j made of cells (functions
    /// of three variables) and AND/OR gates, and a unit clause asking for at
    /// most `k` disagreements.  Returns the formula and the least number of
    /// disagreements over all secrets.
    fn mdp(n: usize, eqs: &[([i32; 3], bool)], k: usize) -> (usize, Vec<Vec<i32>>, usize) {
        let mut nv = n as i32;
        let mut cls: Vec<Vec<i32>> = Vec::new();
        let mut s: Vec<Option<i32>> = vec![None; k + 2]; // s[j]: at least j of the d seen so far; None is false
        for &(xs, o) in eqs {
            nv += 1;
            let d = nv;
            let vs = [xs[0], xs[1], xs[2], d];
            for m in 0..16u32 {
                // forbid the assignments whose parity is not o
                if (m.count_ones() % 2 == 1) != o {
                    cls.push((0..4).map(|i| if m >> i & 1 == 1 { -vs[i] } else { vs[i] }).collect());
                }
            }
            let mut next = s.clone();
            for j in 1..=k + 1 {
                let below = if j == 1 { Some(0) } else { s[j - 1] }; // Some(0): true
                next[j] = match (s[j], below) {
                    (None, None) => None,
                    (p, None) => p,
                    (None, Some(0)) => Some(d),
                    (Some(p), Some(0)) => {
                        nv += 1;
                        cls.extend([vec![-p, nv], vec![-d, nv], vec![-nv, p, d]]);
                        Some(nv)
                    }
                    (None, Some(q)) => {
                        nv += 1;
                        cls.extend([vec![nv, -d, -q], vec![-nv, d], vec![-nv, q]]);
                        Some(nv)
                    }
                    (Some(p), Some(q)) => {
                        // the cell s' = p | (d & q)
                        nv += 1;
                        cls.extend([vec![-p, nv], vec![-d, -q, nv], vec![-nv, p, d], vec![-nv, p, q]]);
                        Some(nv)
                    }
                };
            }
            s = next;
        }
        cls.push(vec![-s[k + 1].expect("the bound constrains something")]);
        let least = (0..1u32 << n).map(|x| {
            eqs.iter().filter(|&&(xs, o)| {
                let par = xs.iter().fold(false, |acc, &i| acc ^ (x >> (i - 1) & 1 == 1));
                par != o
            }).count()
        }).min().unwrap();
        (nv as usize, cls, least)
    }

    #[test]
    fn cells_and_xors_on_four_variables() {
        let eqs: Vec<([i32; 3], bool)> = vec![
            ([3, 5, 6], false), ([1, 4, 7], false), ([1, 4, 6], false), ([2, 3, 4], false), ([1, 5, 7], false),
            ([1, 2, 6], true), ([3, 4, 7], true), ([2, 5, 8], false), ([1, 2, 3], false), ([1, 2, 7], false),
            ([2, 3, 7], true), ([4, 5, 6], false),
        ];
        let (_, _, least) = mdp(8, &eqs, 1);
        assert_eq!(least, 2);
        // at most least - 1 disagreements: no secret will do
        {
            let (nv, cls, _) = mdp(8, &eqs, least - 1);
            match solve(nv, &cls, &SimOptions::default()) {
                Sim::Exhausted { stats, cert } => {
                    assert_eq!(stats.inputs, 8);
                    assert!(stats.cells > 0);
                    assert_eq!(cert.check_static(&cls), Ok(()));
                    assert!(cert.gates.iter().any(|g| matches!(g, EsimGate::Lut { .. })));
                    // a table entry flipped is caught
                    let mut bad = cert.clone();
                    for g in bad.gates.iter_mut() {
                        if let EsimGate::Lut { tt, .. } = g {
                            *tt ^= 1;
                            break;
                        }
                    }
                    assert!(bad.check_static(&cls).is_err());
                }
                _ => panic!("expected exhaustion"),
            }
        }
        // at most least disagreements: a secret will do
        let (nv, cls, _) = mdp(8, &eqs, least);
        match solve(nv, &cls, &SimOptions::default()) {
            Sim::Sat { model, stats } => {
                assert!(model_satisfies(&model, &cls));
                assert_eq!(stats.inputs, 8);
            }
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn cells_of_five_variables() {
        // A miter of two forms of a & majority(b, c, d).  The first is one cell
        // of five variables, as in the datapath equivalence instances:
        // (-x | a), (-x | b | c), (-x | b | d), (-x | c | d),
        // (x | -a | -b | -c), (x | -a | -b | -d), (x | -a | -c | -d).
        // The second is a majority cell m and an AND gate y = a & m.
        let (a, b, c, d, x, m, y, o) = (1, 2, 3, 4, 5, 6, 7, 8);
        let miter = |second_is_or: bool| -> Vec<Vec<i32>> {
            let mut cls: Vec<Vec<i32>> = vec![
                vec![-x, a], vec![-x, b, c], vec![-x, b, d], vec![-x, c, d],
                vec![x, -a, -b, -c], vec![x, -a, -b, -d], vec![x, -a, -c, -d],
                vec![-b, -c, m], vec![-b, -d, m], vec![-c, -d, m], vec![b, c, -m], vec![b, d, -m], vec![c, d, -m],
            ];
            if second_is_or {
                cls.extend([vec![-y, a, m], vec![y, -a], vec![y, -m]]); // a bug: y = a | m
            } else {
                cls.extend([vec![y, -a, -m], vec![-y, a], vec![-y, m]]);
            }
            cls.extend(xor3(o, x, y));
            cls.push(vec![o]); // the two differ
            cls
        };
        let cls = miter(false);
        match solve(8, &cls, &SimOptions::default()) {
            Sim::Exhausted { stats, cert } => {
                assert!(stats.cells >= 2);
                assert_eq!(cert.check_static(&cls), Ok(()));
                let mut bad = cert.clone();
                let mut flipped = false;
                for g in bad.gates.iter_mut() {
                    if let EsimGate::Lut4 { tt, .. } = g {
                        *tt ^= 1 << 15; // a = b = c = d = 1: x is 1
                        flipped = true;
                        break;
                    }
                }
                assert!(flipped, "the cell of x is a gate of four arguments");
                assert!(bad.check_static(&cls).is_err());
                let mut text = Vec::new();
                cert.write(&mut text).unwrap();
                assert!(String::from_utf8(text).unwrap().contains("\ng u "));
            }
            _ => panic!("expected exhaustion"),
        }
        // with the bug the two differ when a = 0 and the majority holds
        let sat = miter(true);
        match solve(8, &sat, &SimOptions::default()) {
            Sim::Sat { model, .. } => assert!(model_satisfies(&model, &sat)),
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn respects_the_input_limit() {
        let (nv, cls) = circuit(&[(19, true)]);
        let opt = SimOptions { max_inputs: 5, ..SimOptions::default() };
        assert!(matches!(solve(nv, &cls, &opt), Sim::NotApplicable(_)));
    }
}

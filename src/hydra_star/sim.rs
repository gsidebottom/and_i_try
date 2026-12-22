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
//! * Table gates: from the clauses no XOR or AND/OR gate took, a set of at
//!   most five variables over which some variable is a function of the
//!   others: under every assignment of the others, a clause inside the set
//!   contains it and every literal the clause has on the others is false, so
//!   that the clause forces it.  The gate is known by the table of that
//!   function.  The counters of cardinality encodings are made of such gates.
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
//! * Where both of those readings need more inputs than the limit, a third
//!   orients the gates as written from the constants ([`from_constants`]): a
//!   gate with one unknown variable defines it, and where no gate has one,
//!   one more variable becomes an input.  It reads a circuit whose inputs
//!   and outputs are both pinned, where peeling has no variable to start at.
//!
//! The sweep goes through the patterns a block at a time (see [`Sweep`]): a
//! block is the patterns of a few inputs, 64 to a word, with the other
//! inputs fixed.  Consecutive blocks differ in one of those other inputs,
//! and only the gates that depend on it are evaluated again.
//!
//! A pattern that passes every constraint gives a model by evaluating the
//! circuit once; the caller checks it against every clause, so a wrong
//! recognition can cost time but cannot produce a wrong SAT.  When no
//! pattern passes, the formula is unsatisfiable (the gates and constraints
//! are all implied by its clauses), and `Exhausted` carries an ESIM
//! certificate of that ([`EsimCert`]): the constants with the clauses that
//! force them, the inputs, the gates in evaluation order with the clauses
//! that justify them, and the clauses tested.  The checkers `esim_check`
//! (`proof/Esim`, proved sound in Lean) and `esim_check_rs` (`verus/`,
//! verified with Verus) verify the justifications and re-run the sweep; the
//! solver runs the Verus one's tests that need no sweep before it holds a
//! certificate ([`EsimCert::check_static`]).
//!
//! On macOS the sweep can run on the GPU instead ([`SimOptions::gpu`], the
//! solver's `--sim-gpu`; `sim_gpu.rs`).  Everything else is the same: the
//! model is evaluated again here and checked by the caller, and an
//! exhausted GPU sweep has the same certificate as a CPU sweep.

use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

#[cfg(target_os = "macos")]
#[path = "sim_gpu.rs"]
mod gpu;

/// Which kernel sweeps on the GPU (`sim_gpu.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuKernel {
    /// One kernel for every circuit: it reads the steps and checks from
    /// buffers and keeps the signals' values in device memory.
    Interpreted,
    /// A kernel generated for the circuit and compiled when the sweep
    /// starts: each step a line of code, the values in registers.
    Compiled,
}

#[derive(Clone, Debug)]
pub struct SimOptions {
    pub max_inputs: usize,
    /// The most word operations a sweep may cost ([`SimStats::work`]).
    pub max_work: f64,
    pub threads: usize,
    pub deadline: Option<Instant>,
    /// A row, a signal's values on the patterns of a block, is 2^`row_log2`
    /// words.  It is halved, down to 32 words at the least, while the rows
    /// of all the signals take more than `block_bytes` bytes, and it is
    /// shorter where the circuit has fewer than 6 + `row_log2` inputs.
    ///
    /// The defaults are measured on the performance cores of an Apple M4 Pro
    /// (`doc/hydra_star.md`): a sweep does the most word operations a cycle
    /// with rows of 128 words, alone and with ten sweeps at a time, as long
    /// as its block is within its share of the second-level cache, 16 MB for
    /// five cores.  Under 32 words a row the cost of starting a gate's loop
    /// is most of the sweep, whatever the block takes.
    pub row_log2: usize,
    pub block_bytes: usize,
    /// Sweep on the GPU with this kernel (macOS only) in place of the CPU
    /// threads.  Where the GPU sweep cannot run, the CPU sweeps if the
    /// sweep is within `max_work`, and [`SimStats::gpu`] says why.
    pub gpu: Option<GpuKernel>,
    /// The most word operations a GPU sweep may cost.  The GPU evaluates
    /// every step and check on every word, so its count is
    /// [`SimStats::full_work`], in words of 64 patterns.
    pub max_gpu_work: f64,
    /// With `gpu`: the GPU sweeps only where that is estimated to be faster
    /// than the CPU's sweep.  False: the GPU sweeps whatever the work.  See
    /// [`gpu_is_faster`].
    pub gpu_only_if_faster: bool,
}

/// The word operations a sweep on the CPU may cost for each second of the
/// time limit and each thread: half the slowest rate of the complete sweeps
/// of the run of 30 November, 2.5e9 a second on a performance core of an
/// Apple M4 Pro with ten jobs at a time (`doc/hydra_star.md`).  So a sweep at
/// the limit takes half the time limit there, and it ends in time on a
/// machine two times slower.  The deadline ends a sweep 5 s before the time
/// limit in any case.
///
/// Until 6 December the limit was 2e8 a second, at most 1e12 a thread: 4% to
/// 8% of the time limit.  It left the two `quad_res` circuits of the scored
/// 2026 list, 2.5e12 and 5.8e12, to the engine, which did not solve them.
pub const WORK_PER_SECOND: f64 = 1.25e9;

/// The time limit [`default_max_work`] takes where there is none, in
/// seconds: that of the competition's main track.
pub const DEFAULT_TIME_LIMIT_SECS: u64 = 5000;

/// The default work limit of a sweep on the CPU, [`SimOptions::max_work`]:
/// [`WORK_PER_SECOND`] for each second of the time limit (0: none, taken as
/// [`DEFAULT_TIME_LIMIT_SECS`]) and each thread.
pub fn default_max_work(time_limit_secs: u64, threads: usize) -> f64 {
    let t = if time_limit_secs > 0 { time_limit_secs } else { DEFAULT_TIME_LIMIT_SECS };
    threads.max(1) as f64 * WORK_PER_SECOND * t as f64
}

impl Default for SimOptions {
    fn default() -> Self {
        SimOptions { max_inputs: 40, max_work: default_max_work(0, 1), threads: 1, deadline: None, row_log2: 7, block_bytes: 4 << 20, gpu: None,
                     max_gpu_work: 1.0e14, gpu_only_if_faster: true }
    }
}

#[derive(Clone, Debug, Default)]
pub struct SimStats {
    pub xor_gates: usize,
    pub and_gates: usize,
    /// Functions of up to four variables read as table gates.
    pub table_gates: usize,
    pub constraints: usize,
    pub inputs: usize,
    /// Undefined variables that unit propagation fixes.
    pub constants: usize,
    /// The reading with the constants substituted into the gates was used.
    pub substituted: bool,
    /// The reading that orients the gates from the constants was used: the
    /// other two were over the input limit.
    pub from_constants: bool,
    pub patterns: f64,
    pub tested: f64,
    /// Word operations of the whole sweep: a gate or a constraint on one
    /// word of patterns is one.
    pub work: f64,
    /// What `work` would be with every gate and constraint evaluated on
    /// every block.
    pub full_work: f64,
    /// Words in a row: a signal's values on the patterns of a block.
    pub row_words: usize,
    pub seconds: f64,
    /// With [`SimOptions::gpu`]: the device, the kernel and its times, or
    /// why the sweep ran on the CPU.
    pub gpu: Option<String>,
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
/// input pattern passes every test clause.  Text form (clause indices from
/// 1 in file order):
///
/// ```text
/// esim 2 <nv> <inputs> <constants> <gates> <tests>
/// k <literal> <clause>                  a constant and the clause that forces it
/// i <variable> ...                      inputs
/// g 4 <table> <out> <a> <b> <c> <d> <clause> ...
///                                       out = bit a + 2b + 4c + 8d of the table
/// g 3 <table> <out> <a> <b> <c> <clause> ...
///                                       out = bit a + 2b + 4c of the table
/// g x <k> <out> <a> <b> <clause> ...    out = a xor b xor k
/// g b <k> <out> <a> <clause> ...        out = a xor k
/// g a <out> <a> <b> <clause> ...        out = a and b, as literals
/// t <clause> ...                        test clauses
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EsimCert {
    pub nv: usize,
    /// (literal true in every model, clause that forces it), in propagation order
    pub consts: Vec<(i32, u32)>,
    pub inputs: Vec<u32>,
    pub gates: Vec<EsimGate>,
    pub tests: Vec<u32>,
}

impl EsimCert {
    pub fn write<W: Write>(&self, w: &mut W) -> std::io::Result<()> {
        writeln!(w, "esim 2 {} {} {} {} {}", self.nv, self.inputs.len(), self.consts.len(), self.gates.len(), self.tests.len())?;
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
                    write!(w, "g 3 {} {} {} {} {}", tt, out, a, b, c)?;
                    cls
                }
                EsimGate::Lut4 { tt, out, a, b, c, d, cls } => {
                    write!(w, "g 4 {} {} {} {} {} {}", tt, out, a, b, c, d)?;
                    cls
                }
            };
            for c in cls {
                write!(w, " {}", c)?;
            }
            writeln!(w)?;
        }
        for chunk in self.tests.chunks(16) {
            write!(w, "t")?;
            for c in chunk {
                write!(w, " {}", c)?;
            }
            writeln!(w)?;
        }
        Ok(())
    }

    /// The checker's checks that need no sweep, by the checker verified with
    /// Verus: `certcheck::esim::check_static` in `verus/src/esim.rs`, the
    /// first part of its `check`, on the certificate's text as [`Self::write`]
    /// writes it and the checker's own reader reads it back.  Each constant
    /// is forced by its clause, each gate is justified by its clauses under
    /// every assignment of its arguments and reads only variables that have
    /// a value by then, and each test clause is over such variables.  The
    /// solver runs it on its own certificate before it holds it.
    pub fn check_static(&self, clauses: &[Vec<i32>]) -> Result<(), String> {
        let mut text = Vec::new();
        self.write(&mut text).map_err(|e| format!("cannot write the certificate: {}", e))?;
        let text = String::from_utf8(text).map_err(|e| format!("the certificate is not text: {}", e))?;
        let c = certcheck::esim::parse_esim(&text)?;
        if certcheck::esim::check_static(clauses, &c) {
            Ok(())
        } else {
            Err("the verified ESIM checker rejects the certificate".into())
        }
    }
}

/// A relation the clauses imply.  `Xor`: v[0] ^ ... ^ v[n-1] = rhs, n = 2..4.
/// `And`: lit(out) = lit(a) & lit(b).  `Table`: over v[..n] (n <= 5), each
/// position in the mask `def` is a function of the others, and `tt[p]` is
/// its table: bit m is its value when the j-th other variable (in position
/// order) has bit j of m.
#[derive(Clone, Debug)]
enum Rel {
    Xor { v: [u32; 4], n: u8, rhs: bool },
    And { out: i32, a: i32, b: i32 },
    Table { v: [u32; 5], n: u8, def: u8, tt: [u16; 5] },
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
        Rel::Table { v, n, .. } => (*v, *n as usize),
        Rel::And { out, a, b } => ([out.unsigned_abs(), a.unsigned_abs(), b.unsigned_abs(), 0, 0], 3),
    }
}

fn can_define(r: &Rel, v: u32) -> bool {
    match r {
        Rel::Xor { .. } => true,
        Rel::And { out, .. } => out.unsigned_abs() == v,
        Rel::Table { v: vs, n, def, .. } => vs[..*n as usize].iter().position(|&x| x == v).is_some_and(|p| def >> p & 1 == 1),
    }
}

/// The assignment of a table gate's `n` variables, a position mask: position
/// `p` has `xp` and the others, in position order, have the bits of `m`.
fn table_assignment(n: usize, p: usize, m: u16, xp: bool) -> u8 {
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

/// The table of position `p` as a function of the others, from the clauses
/// given as (positive, negative) position masks; `None` when under some
/// assignment of the others no clause forces it.  A clause forces it when
/// it has the variable and every literal it has on the others is false.
fn table_from_clauses(n: usize, cls: &[(u8, u8)], p: usize) -> Option<u16> {
    let bp = 1u8 << p;
    let mut tt = 0u16;
    for m in 0..(1u16 << (n - 1)) {
        let asg = table_assignment(n, p, m, false);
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
fn table_implies(n: usize, p: usize, tt: u16, pos: u8, neg: u8) -> bool {
    (0..(1u16 << (n - 1))).all(|m| {
        let asg = table_assignment(n, p, m, tt >> m & 1 == 1);
        pos & asg != 0 || neg & !asg != 0
    })
}

/// A table over k <= 4 arguments as a table over (a, b, c, d), the missing
/// arguments repeating a: entry a + 2b + 4c + 8d is entry (the first k bits).
fn pad_table(tt: u16, k: usize) -> u16 {
    (0..16u16).filter(|&i| tt >> (i & ((1 << k) - 1)) & 1 == 1).fold(0, |t, i| t | 1 << i)
}

/// A table gate: the variable at position `p` from the others, as
/// (out, [a, b, c, d], table over (a, b, c, d), number of real arguments).
fn table_gate(vs: &[u32; 5], n: usize, tt: &[u16; 5], p: usize) -> (u32, [u32; 4], u16, usize) {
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

/// The (positive, negative) position masks of a clause over a table gate's variables.
fn clause_masks(vs: &[u32], c: &[i32]) -> (u8, u8) {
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

/// An orientation of the relations as written that starts from the constants
/// (`fixed[v] != 0`), or `None` when it needs more than `max_inputs` inputs.
///
/// Abstract view.  A variable is *known* when it is a constant, an input, or
/// defined by a relation.  At the start the constants are known.  Step 1,
/// repeated: a relation with exactly one unknown variable, which it may
/// define, defines it.  Step 2, when step 1 applies to no relation and a
/// variable is unknown: one unknown variable becomes an input, and step 1
/// resumes.  A relation whose variables all became known without it
/// defining one is a constraint.  The variables are evaluated in the order
/// in which they became known, so each is written before it is read.
///
/// Why.  Peeling starts at a variable that no relation reads.  In a circuit
/// whose inputs and outputs are both pinned by unit clauses no free variable
/// is such a start, peeling gives relations up, and each relation given up
/// in the wrong place costs an input.  The two steps need no such start.
///
/// Which variable a relation may define.  An AND/OR gate defines its
/// output, and a table gate in which one variable only is a function of the
/// others defines that variable.  An XOR on three or four variables is the
/// sum of an adder when exactly one of its variables has all the others
/// among the inputs of one AND/OR gate or one such table gate, the adder's
/// carry: the XOR defines that variable.  The variables that these three
/// kinds of relation define are the *gate outputs*.  No other relation
/// defines a gate output, so that no XOR is read against the direction of
/// the adder it belongs to.  Any other XOR defines any of its variables that
/// is not a gate output, and a table gate in which several variables are
/// functions of the others defines any of those that is not a gate output.
///
/// Which variable becomes an input.  An unknown variable that is not a gate
/// output goes before one that is: a gate output that becomes an input
/// leaves its gate a constraint.  Next, the score decides: the number of
/// relations with two unknown variables, the candidate and one that the
/// relation may define, since with the candidate known each of them defines
/// a variable.  The highest score wins.  Ties go to the variable in more
/// relations that have a known variable, then to the lower number.
///
/// A constraint whose clauses each have a literal that the constants make
/// true is dropped, and with it every relation among constants only: unit
/// propagation has satisfied those clauses.
///
/// Cost.  A relation defines one variable at most, so the function returns
/// `None` at once when the unknown variables outnumber the relations that
/// have one by more than `max_inputs`.  Step 1 visits a relation once for
/// each of its variables: work O(L) for L variable occurrences in the
/// relations.  Step 2 is one pass over the relations and the variables and
/// happens at most `max_inputs` times: work O(max_inputs * (L + nvars)).
/// Space O(L + nvars).  Sequential.
fn from_constants(nvars: usize, rels: &[Rel], rel_cls: &[Vec<u32>], clauses: &[Vec<i32>], fixed: &[i8], occurs: &[bool],
                  max_inputs: usize) -> Option<Orientation> {
    let free = |x: u32| fixed[x as usize] == 0;
    let mut occ: Vec<Vec<u32>> = vec![Vec::new(); nvars + 1];
    let mut unknown: Vec<u32> = vec![0; rels.len()]; // the unknown variables of each relation
    let mut is_output = vec![false; nvars + 1]; // the gate outputs
    // the sets of two and of three inputs of an AND/OR gate or of a table gate that defines one variable only
    let mut pairs: HashSet<[u32; 2]> = HashSet::new();
    let mut triples: HashSet<[u32; 3]> = HashSet::new();
    let mut with_free = 0usize;
    for (ri, r) in rels.iter().enumerate() {
        let (vs, n) = rel_vars(r);
        for &x in &vs[..n] {
            if free(x) {
                occ[x as usize].push(ri as u32);
                unknown[ri] += 1;
            }
        }
        with_free += (unknown[ri] > 0) as usize;
        let ins: Vec<u32> = match r {
            Rel::And { out, a, b } => {
                is_output[out.unsigned_abs() as usize] = true;
                vec![a.unsigned_abs(), b.unsigned_abs()]
            }
            Rel::Table { v, n, def, .. } if def.count_ones() == 1 => {
                let p = def.trailing_zeros() as usize;
                is_output[v[p] as usize] = true;
                (0..*n as usize).filter(|&q| q != p).map(|q| v[q]).collect()
            }
            _ => continue,
        };
        for i in 0..ins.len() {
            for j in i + 1..ins.len() {
                let mut two = [ins[i], ins[j]];
                two.sort_unstable();
                pairs.insert(two);
                for k in j + 1..ins.len() {
                    let mut three = [ins[i], ins[j], ins[k]];
                    three.sort_unstable();
                    triples.insert(three);
                }
            }
        }
    }
    let mut left = (1..=nvars).filter(|&v| occurs[v] && fixed[v] == 0).count(); // unknown variables
    if left > with_free + max_inputs {
        return None;
    }
    // the sums of adders: the variable that each defines, 0 for a relation that is no sum
    let mut sum_output: Vec<u32> = vec![0; rels.len()];
    for (ri, r) in rels.iter().enumerate() {
        let Rel::Xor { v, n, .. } = r else { continue };
        let n = *n as usize;
        let mut out = 0u32;
        let mut outs = 0usize;
        for p in 0..n {
            let mut others: Vec<u32> = (0..n).filter(|&q| q != p).map(|q| v[q]).collect();
            others.sort_unstable();
            let carried = match others.len() {
                2 => pairs.contains(&[others[0], others[1]]),
                3 => triples.contains(&[others[0], others[1], others[2]]),
                _ => false,
            };
            if carried {
                out = v[p];
                outs += 1;
            }
        }
        if outs == 1 {
            sum_output[ri] = out;
            is_output[out as usize] = true;
        }
    }
    let may_define = |ri: usize, x: u32| -> bool {
        let r = &rels[ri];
        can_define(r, x) && match r {
            Rel::And { .. } => true,
            Rel::Table { def, .. } => def.count_ones() == 1 || !is_output[x as usize],
            Rel::Xor { .. } => if sum_output[ri] != 0 { sum_output[ri] == x } else { !is_output[x as usize] },
        }
    };
    let mut known: Vec<bool> = (0..=nvars).map(|v| fixed[v] != 0).collect();
    let mut defined = vec![false; nvars + 1];
    let mut defines = vec![false; rels.len()];
    let mut order: Vec<(u32, u32)> = Vec::new();
    let mut ready: Vec<u32> = (0..rels.len() as u32).filter(|&ri| unknown[ri as usize] == 1).collect();
    let mut inputs = 0usize;
    let mut score = vec![0u32; nvars + 1];
    // x becomes known: each relation it is in has one unknown variable fewer
    let learn = |x: u32, known: &mut Vec<bool>, unknown: &mut Vec<u32>, ready: &mut Vec<u32>| {
        known[x as usize] = true;
        for &ri in &occ[x as usize] {
            unknown[ri as usize] -= 1;
            if unknown[ri as usize] == 1 {
                ready.push(ri);
            }
        }
    };
    loop {
        // step 1
        while let Some(ri) = ready.pop() {
            if defines[ri as usize] || unknown[ri as usize] != 1 {
                continue;
            }
            let (vs, n) = rel_vars(&rels[ri as usize]);
            let x = *vs[..n].iter().find(|&&x| !known[x as usize]).unwrap();
            if !may_define(ri as usize, x) {
                continue; // a constraint, once another relation or an input gives x
            }
            defines[ri as usize] = true;
            defined[x as usize] = true;
            order.push((x, ri));
            left -= 1;
            learn(x, &mut known, &mut unknown, &mut ready);
        }
        if left == 0 {
            break;
        }
        if inputs == max_inputs {
            return None;
        }
        // step 2
        score.iter_mut().for_each(|g| *g = 0);
        for (ri, r) in rels.iter().enumerate() {
            if defines[ri] || unknown[ri] != 2 {
                continue;
            }
            let (vs, n) = rel_vars(r);
            let mut two = vs[..n].iter().copied().filter(|&x| !known[x as usize]);
            let (x, y) = (two.next().unwrap(), two.next().unwrap());
            if may_define(ri, y) {
                score[x as usize] += 1;
            }
            if may_define(ri, x) {
                score[y as usize] += 1;
            }
        }
        // (not a gate output, score, relations with a known variable), the lower number on a tie
        let mut best: Option<((bool, u32, usize), u32)> = None;
        for v in 1..=nvars as u32 {
            if !occurs[v as usize] || known[v as usize] {
                continue;
            }
            let near = occ[v as usize].iter().filter(|&&ri| {
                let (vs, n) = rel_vars(&rels[ri as usize]);
                vs[..n].iter().any(|&x| known[x as usize])
            }).count();
            let key = (!is_output[v as usize], score[v as usize], near);
            if best.is_none_or(|(k, _)| key > k) {
                best = Some((key, v));
            }
        }
        let x = best.unwrap().1;
        inputs += 1;
        left -= 1;
        learn(x, &mut known, &mut unknown, &mut ready);
    }
    // the relations that define nothing are constraints, unless the constants satisfy their clauses
    let lit_true = |l: i32| fixed[l.unsigned_abs() as usize] != 0 && (fixed[l.unsigned_abs() as usize] > 0) == (l > 0);
    let checks_rel: Vec<u32> = (0..rels.len() as u32).filter(|&ri| {
        !defines[ri as usize] && rel_cls[ri as usize].iter().any(|&ci| !clauses[ci as usize - 1].iter().any(|&l| lit_true(l)))
    }).collect();
    Some(Orientation { order, checks_rel, defined })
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
            // a table gate with a constant among its variables: its clauses are constraints
            Rel::Table { v, n, .. } => {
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

/// The output of a step and the signals it reads.
fn step_signals(st: &Step) -> (u32, [u32; 4], usize) {
    match *st {
        Step::Xor3 { out, a, b, .. } | Step::And { out, a, b, .. } => (out, [a, b, 0, 0], 2),
        Step::Xor2 { out, a, .. } => (out, [a, 0, 0, 0], 1),
        Step::Xor4 { out, a, b, c, .. } | Step::Lut { out, a, b, c, .. } => (out, [a, b, c, 0], 3),
        Step::Lut4 { out, a, b, c, d, .. } => (out, [a, b, c, d], 4),
    }
}

/// The inputs a check depends on: the union of `sup` over the signals it reads.
fn check_support(ch: &Check, sup: &[u64]) -> u64 {
    let of = |s: &u32| sup[*s as usize];
    match ch {
        Check::Lit { s, .. } => of(s),
        Check::Clause(ls) => ls.iter().fold(0, |m, (s, _)| m | of(s)),
        Check::Xor3 { a, b, c, .. } => of(a) | of(b) | of(c),
        Check::Xor2 { a, b, .. } => of(a) | of(b),
        Check::And { out, a, b, .. } => of(out) | of(a) | of(b),
    }
}

/// One step on a block: its output's row from the rows it reads, `w` words a row.
#[inline(always)]
fn eval_step(st: &Step, luts: &[[u64; 8]], sig: &mut [u64], w: usize) {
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

/// One check on a block: `mask` keeps the patterns on which it holds.
#[inline(always)]
fn eval_check(ch: &Check, sig: &[u64], w: usize, mask: &mut [u64]) {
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

/// The sweep's plan: where each input varies, and which steps and checks to
/// evaluate when one of them changes.
///
/// A block is 2^`lw` words, the 64 * 2^`lw` patterns of 6 + `lw` inputs, the
/// *block inputs*: six of them take their 64 patterns inside a word, the
/// rest across the words.  A signal's row is its value on those patterns.
/// The other inputs, the *outer* ones, are fixed in a block, and block `b`
/// has them at the Gray code of `b`, `b ^ (b >> 1)`.  So block `b` differs
/// from block `b - 1` in one outer input, number `b.trailing_zeros()`, and
/// the rows that differ are those of the steps that depend on it: going to
/// the next block evaluates those steps only, in their order.  Outer input
/// c changes at one block in 2^(c + 1), so the outer inputs are numbered by
/// how many steps and checks depend on them, fewest first, and the block
/// inputs are the 6 + `lw` inputs with the most.
///
/// A check depends on outer inputs as a step does; its *level* is the
/// lowest-numbered of them, or the number of outer inputs when it depends
/// on none.  The checks are in groups by level, highest first, and a thread
/// keeps for each group the patterns that pass its checks and those of the
/// groups before it.  A change of outer input c leaves the groups above
/// level c as they are.
///
/// The blocks are taken in chunks of 2^`chunk_bits`: a thread takes a chunk,
/// sets every outer input and evaluates every step and check at its first
/// block, and goes from block to block through the rest.  Each outer input
/// that changes inside a chunk has its own copy of the steps that depend on
/// it, so that a block reads its steps one after the other; through a list
/// of indices into `steps` the sweep took a tenth more cycles on an
/// efficiency core.  The chunks are shorter where the copies would take
/// more than [`LIST_BYTES`].
struct Sweep {
    lw: usize,
    /// Words in a block.
    w: usize,
    nsig: usize,
    /// The patterns of a word that are input patterns: all 64, unless there are fewer than six inputs.
    valid: u64,
    /// (signal, value) of the constants.
    consts: Vec<(u32, bool)>,
    /// The signals of the block inputs: the first six vary inside a word.
    block_inputs: Vec<u32>,
    /// The signals of the outer inputs.
    outer: Vec<u32>,
    /// For each input, as the caller numbers them, where its value is in
    /// (Gray code of the block, word, pattern in the word) as one number.
    place: Vec<u32>,
    /// The steps in an order to evaluate them in: first the `fixed` ones, which depend on no outer input.
    steps: Vec<Step>,
    luts: Vec<[u64; 8]>,
    fixed: usize,
    /// `by_input[c]`: the steps that depend on outer input c, in their order, for c below `chunk_bits`.
    by_input: Vec<Vec<Step>>,
    /// The checks, by group.
    checks: Vec<Check>,
    groups: Vec<std::ops::Range<usize>>,
    /// The groups whose checks depend on no outer input: the first one, or none.
    fixed_groups: usize,
    /// `from[c]`: the first group at level c or below, for c below `chunk_bits`.
    from: Vec<usize>,
    chunk_bits: usize,
}

/// The most that a sweep's copies of steps, one list for each outer input
/// that changes inside a chunk, may take.
const LIST_BYTES: usize = 1 << 28;

impl Sweep {
    /// `inputs` and `consts` are signals; `steps` are in an order to evaluate
    /// them in.  At most 64 inputs, and 6 + `lw` of them at least unless `lw`
    /// is 0.  A chunk is 2^`max_chunk_bits` blocks, or fewer where the lists
    /// of steps would come to more than `max_list_steps` steps in all.
    #[allow(clippy::too_many_arguments)]
    fn plan(nsig: usize, steps: Vec<Step>, luts: Vec<[u64; 8]>, checks: Vec<Check>, inputs: &[u32], consts: Vec<(u32, bool)>,
            lw: usize, max_chunk_bits: usize, max_list_steps: usize) -> Sweep {
        let n = inputs.len();
        assert!(n <= 64 && (lw == 0 || 6 + lw <= n));
        let nblock = n.min(6 + lw);
        let m = n - nblock;
        // the inputs each signal depends on, as a mask over `inputs`
        let mut sup = vec![0u64; nsig];
        for (j, &s) in inputs.iter().enumerate() {
            sup[s as usize] = 1 << j;
        }
        let step_sup: Vec<u64> = steps.iter().map(|st| {
            let (out, args, k) = step_signals(st);
            let s = args[..k].iter().fold(0, |m, &a| m | sup[a as usize]);
            sup[out as usize] = s;
            s
        }).collect();
        let check_sup: Vec<u64> = checks.iter().map(|ch| check_support(ch, &sup)).collect();
        let mut dependents = vec![0usize; n];
        for &s in step_sup.iter().chain(&check_sup) {
            let mut left = s;
            while left != 0 {
                dependents[left.trailing_zeros() as usize] += 1;
                left &= left - 1;
            }
        }
        let mut by_dependents: Vec<usize> = (0..n).collect();
        by_dependents.sort_by_key(|&j| (dependents[j], j));
        let mut block: Vec<usize> = by_dependents[m..].to_vec();
        block.sort_unstable();
        let mut place = vec![0u32; n];
        let mut outer_bit = vec![0u64; n]; // an outer input's bit in the masks below; 0 for a block input
        for (p, &j) in block.iter().enumerate() {
            place[j] = p as u32;
        }
        for (c, &j) in by_dependents[..m].iter().enumerate() {
            place[j] = (6 + lw + c) as u32;
            outer_bit[j] = 1 << c;
        }
        let outer_mask = |s: u64| {
            let (mut left, mut mask) = (s, 0u64);
            while left != 0 {
                mask |= outer_bit[left.trailing_zeros() as usize];
                left &= left - 1;
            }
            mask
        };
        // A step reads only signals that depend on no more than it does, so
        // the fixed steps can all go first.
        let step_outer: Vec<u64> = step_sup.iter().map(|&s| outer_mask(s)).collect();
        let fixed = step_outer.iter().filter(|&&o| o == 0).count();
        let mut ordered: Vec<(u64, Step)> = Vec::with_capacity(steps.len());
        for want_fixed in [true, false] {
            ordered.extend(step_outer.iter().zip(&steps).filter(|&(&o, _)| (o == 0) == want_fixed).map(|(&o, &st)| (o, st)));
        }
        let mut by_input: Vec<Vec<Step>> = Vec::new();
        let mut listed = 0usize;
        while by_input.len() < max_chunk_bits.min(m) {
            let c = by_input.len();
            let list: Vec<Step> = ordered.iter().filter(|(o, _)| o >> c & 1 == 1).map(|&(_, st)| st).collect();
            if listed + list.len() > max_list_steps {
                break;
            }
            listed += list.len();
            by_input.push(list);
        }
        let chunk_bits = by_input.len();
        let mut leveled: Vec<(usize, Check)> = check_sup.iter().zip(checks).map(|(&s, ch)| {
            let o = outer_mask(s);
            (if o == 0 { m } else { o.trailing_zeros() as usize }, ch)
        }).collect();
        leveled.sort_by_key(|&(level, _)| std::cmp::Reverse(level));
        let mut groups: Vec<std::ops::Range<usize>> = Vec::new();
        let mut group_level: Vec<usize> = Vec::new();
        for (i, &(level, _)) in leveled.iter().enumerate() {
            if group_level.last() == Some(&level) {
                groups.last_mut().unwrap().end = i + 1;
            } else {
                groups.push(i..i + 1);
                group_level.push(level);
            }
        }
        Sweep {
            lw,
            w: 1 << lw,
            nsig,
            valid: if n >= 6 { !0 } else { (1u64 << (1u32 << n)) - 1 },
            consts,
            block_inputs: block.iter().map(|&j| inputs[j]).collect(),
            outer: by_dependents[..m].iter().map(|&j| inputs[j]).collect(),
            place,
            steps: ordered.into_iter().map(|(_, st)| st).collect(),
            luts,
            fixed,
            by_input,
            checks: leveled.into_iter().map(|(_, ch)| ch).collect(),
            fixed_groups: group_level.iter().filter(|&&level| level == m).count(),
            from: (0..chunk_bits).map(|c| group_level.iter().filter(|&&level| level > c).count()).collect(),
            groups,
            chunk_bits,
        }
    }

    fn chunks(&self) -> u64 {
        1u64 << (self.outer.len() - self.chunk_bits)
    }

    /// The word operations of the sweep by `threads` threads.
    fn work(&self, threads: usize) -> f64 {
        let checks_from = |g: usize| self.groups[g..].iter().map(|r| r.len()).sum::<usize>();
        let once = self.fixed + self.checks.len() - checks_from(self.fixed_groups);
        // the first block of a chunk, then one outer input at a time: input c at 2^(chunk_bits - 1 - c) blocks
        let mut chunk = (self.steps.len() - self.fixed + checks_from(self.fixed_groups)) as f64;
        for c in 0..self.chunk_bits {
            chunk += (1u64 << (self.chunk_bits - 1 - c)) as f64 * (self.by_input[c].len() + checks_from(self.from[c])) as f64;
        }
        self.w as f64 * (threads as f64 * once as f64 + self.chunks() as f64 * chunk)
    }

    /// The input values at pattern `bit` of word `x` of block `blk`: bit j is input j's, as the caller numbers them.
    fn inputs_at(&self, blk: u64, x: usize, bit: u32) -> u64 {
        let at = ((blk ^ (blk >> 1)) << (6 + self.lw)) | ((x as u64) << 6) | bit as u64;
        self.place.iter().enumerate().fold(0, |pat, (j, &q)| pat | (at >> q & 1) << j)
    }
}

/// Whether the GPU's sweep is estimated to end before the CPU's: the CPU's
/// time from `work`, its word operations, at 4e9 a second a thread; the
/// GPU's from its start, 0.05 s and 0.15 ms a step or check to generate and
/// compile the kernel.  The GPU's sweep itself is left out: it is 7 to 100
/// times faster than one thread where the start matters at all.  Measured on
/// an Apple M4 Pro on 6 December (`doc/hydra_star.md`): the kernel of
/// 3,051 steps and checks started in 0.35 s, of 30,491 in 2.7 s and of
/// 69,510 in 10.8 s, where one thread swept those circuits in 11.1 s,
/// 0.23 s and 0.18 s.
fn gpu_is_faster(work: f64, threads: usize, steps_and_checks: usize) -> (bool, f64, f64) {
    let cpu = work / (4.0e9 * threads.max(1) as f64);
    let gpu = 0.05 + 1.5e-4 * steps_and_checks as f64;
    (gpu < cpu, cpu, gpu)
}

/// A thread's rows: every signal's values on the patterns of the block it is at.
struct SweepState<'a> {
    sw: &'a Sweep,
    sig: Vec<u64>,
    /// A row for each group and one more: row 0 is the input patterns, row
    /// g + 1 the patterns of row g that pass the checks of group g.
    pass: Vec<u64>,
    /// The outer inputs' values, input c at bit c: the Gray code of the block.
    gray: u64,
}

impl<'a> SweepState<'a> {
    /// The constants, the block inputs, and the steps and checks that depend on no outer input.
    fn new(sw: &'a Sweep) -> Self {
        let w = sw.w;
        let mut sig = vec![0u64; sw.nsig * w];
        for &(s, b) in &sw.consts {
            sig[s as usize * w..(s as usize + 1) * w].fill(if b { !0 } else { 0 });
        }
        for (p, &s) in sw.block_inputs.iter().enumerate() {
            for x in 0..w {
                sig[s as usize * w + x] = if p < 6 { LOW[p] } else if (x >> (p - 6)) & 1 == 1 { !0 } else { 0 };
            }
        }
        let mut st = SweepState { sw, sig, pass: vec![sw.valid; (sw.groups.len() + 1) * w], gray: 0 };
        for step in &sw.steps[..sw.fixed] {
            eval_step(step, &sw.luts, &mut st.sig, w);
        }
        st.check(0, sw.fixed_groups);
        st
    }

    /// The rows of groups `from..to`, each from the row before it.
    fn check(&mut self, from: usize, to: usize) {
        let (sw, w) = (self.sw, self.sw.w);
        for g in from..to {
            let (before, rest) = self.pass.split_at_mut((g + 1) * w);
            let row = &mut rest[..w];
            row.copy_from_slice(&before[g * w..]);
            for ch in &sw.checks[sw.groups[g].clone()] {
                eval_check(ch, &self.sig, w, row);
            }
        }
    }

    /// To block `blk` from any block: every outer input, and every step and check that depends on one.
    fn start(&mut self, blk: u64) {
        let (sw, w) = (self.sw, self.sw.w);
        self.gray = blk ^ (blk >> 1);
        for (c, &s) in sw.outer.iter().enumerate() {
            let s = s as usize;
            self.sig[s * w..(s + 1) * w].fill(if self.gray >> c & 1 == 1 { !0 } else { 0 });
        }
        for step in &sw.steps[sw.fixed..] {
            eval_step(step, &sw.luts, &mut self.sig, w);
        }
        self.check(sw.fixed_groups, sw.groups.len());
    }

    /// To block `blk` from block `blk - 1` of the same chunk: the one outer
    /// input that differs, and the steps and checks that depend on it.
    /// False when no check does: the patterns that pass are those of the
    /// block before.
    fn step(&mut self, blk: u64) -> bool {
        let (sw, w) = (self.sw, self.sw.w);
        let c = blk.trailing_zeros() as usize;
        self.gray ^= 1 << c;
        debug_assert!(c < sw.chunk_bits && self.gray == blk ^ (blk >> 1));
        let s = sw.outer[c] as usize;
        self.sig[s * w..(s + 1) * w].fill(if self.gray >> c & 1 == 1 { !0 } else { 0 });
        for step in &sw.by_input[c] {
            eval_step(step, &sw.luts, &mut self.sig, w);
        }
        self.check(sw.from[c], sw.groups.len());
        sw.from[c] < sw.groups.len()
    }

    /// The patterns of the block that pass every check, a word of 64 at a time.
    fn passing(&self) -> &[u64] {
        &self.pass[self.sw.groups.len() * self.sw.w..]
    }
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
    // table gates: from the clauses no gate took, sets of at most five
    // variables over which one is a function of the others.  Candidates: the
    // variable sets of those clauses and the unions of two or three that share
    // a variable; smaller sets first, and a clause goes to one gate at most.
    let mut n_table = 0usize;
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
                    // a third set, for the table gates on five variables (four arguments)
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
            let masks: Vec<(u8, u8)> = ids.iter().map(|&ci| clause_masks(&set, &clauses[ci as usize])).collect();
            let mut def = 0u8;
            let mut tt = [0u16; 5];
            for p in 0..n {
                if let Some(t) = table_from_clauses(n, &masks, p) {
                    def |= 1 << p;
                    tt[p] = t;
                }
            }
            if def == 0 {
                continue;
            }
            let mut v = [0u32; 5];
            v[..n].copy_from_slice(&set);
            rels.push(Rel::Table { v, n: n as u8, def, tt });
            rel_cls.push(ids.iter().map(|&ci| ci + 1).collect());
            for &ci in &ids {
                taken[ci as usize] = true;
                used[ci as usize] = true; // until orientation shows which ones the gate implies
            }
            n_table += 1;
        }
    }
    if n_xor3 + n_and + n_table == 0 {
        return na("no gates");
    }
    // ---- orientation: the gates as written, and with the constants substituted
    let count_inputs = |o: &Orientation| (1..=nvars).filter(|&v| occurs[v] && !o.defined[v] && fixed[v] == 0).count();
    let mut plan = orient(nvars, &rels);
    let mut plain_cls: Vec<u32> = Vec::new();
    let mut substituted = false;
    let mut from_the_constants = false;
    if !trail.is_empty() {
        let (sub_rels, sub_cls, sub_plain) = substitute(&rels, &rel_cls, &fixed);
        let sub_plan = orient(nvars, &sub_rels);
        // fewer inputs, and on a tie fewer relations and clauses left as constraints
        let as_written = (count_inputs(&plan), plan.checks_rel.len());
        let with_constants = (count_inputs(&sub_plan), sub_plan.checks_rel.len() + sub_plain.len());
        // Where both readings are over the input limit, a third: the gates as
        // written, oriented from the constants.  It is tried only there, so a
        // formula that either reading admits is read as before.
        let third = if as_written.0.min(with_constants.0) > opt.max_inputs {
            from_constants(nvars, &rels, &rel_cls, clauses, &fixed, &occurs, opt.max_inputs)
        } else {
            None
        };
        if let Some(p) = third {
            plan = p;
            from_the_constants = true;
        } else if with_constants <= as_written {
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
            Rel::Table { v: vs, n, tt, .. } => {
                let p = vs[..*n as usize].iter().position(|&x| x == v).unwrap();
                let (out, args, t16, k) = table_gate(vs, *n as usize, tt, p);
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
    // a table gate's clauses that say more than its function stay constraints
    for &(v, ri) in &order {
        if let Rel::Table { v: vs, n, tt, .. } = &rels[ri as usize] {
            let n = *n as usize;
            let p = vs[..n].iter().position(|&x| x == v).unwrap();
            for &ci in &rel_cls[ri as usize] {
                let (pos, neg) = clause_masks(&vs[..n], &clauses[ci as usize - 1]);
                if !table_implies(n, p, tt[p], pos, neg) {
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
            // an XOR on four variables or a table gate: its clauses, one by one
            _ => {
                for &ci in &rel_cls[ri as usize] {
                    clause_check(ci, &mut checks, &mut check_cls);
                }
            }
        }
    }
    let mut stats = SimStats { xor_gates: n_xor3 + n_xor2, and_gates: n_and, table_gates: n_table, constraints: checks.len(), inputs: n,
                               constants: constants.len(), substituted, from_constants: from_the_constants, patterns: 2f64.powi(n as i32),
                               ..Default::default() };
    // the sweep's plan keeps a set of inputs in a machine word
    if n > 64 {
        return na("more than 64 inputs");
    }
    // ---- block geometry: 2^lw words a row
    let top = n.saturating_sub(6);
    let mut lw = opt.row_log2.min(top);
    while lw > 5 && (nsig as usize) << (lw + 3) > opt.block_bytes {
        lw -= 1;
    }
    let w = 1usize << lw;
    let full_work = 2f64.powi((top - lw) as i32) * w as f64 * (steps.len() + checks.len()) as f64;
    let threads = opt.threads.max(1);
    // Chunks of up to 2^10 blocks: the first block of a chunk costs every step,
    // one block in 1024.  With several threads, 16 chunks a thread or more
    // where there are that many blocks, so that the threads end together.
    let spare = if threads > 1 { (16 * threads).next_power_of_two().trailing_zeros() as usize } else { 0 };
    let chunk_bits = 10usize.min((n - n.min(6 + lw)).saturating_sub(spare));
    let input_sig: Vec<u32> = inputs.iter().map(|&v| idx[v as usize]).collect();
    let const_sig: Vec<(u32, bool)> = constants.iter().map(|&(v, b)| (idx[v as usize], b)).collect();
    let sweep = Sweep::plan(nsig as usize, steps, luts, checks, &input_sig, const_sig, lw, chunk_bits,
                            LIST_BYTES / std::mem::size_of::<Step>());
    stats.full_work = full_work;
    stats.work = sweep.work(threads);
    stats.row_words = w;
    // the GPU's sweep is every step and check on every word, within a limit of its own
    let (faster, cpu_s, gpu_s) = gpu_is_faster(stats.work, threads, sweep.steps.len() + sweep.checks.len());
    let kernel = opt.gpu.filter(|_| full_work <= opt.max_gpu_work && (faster || !opt.gpu_only_if_faster));
    if kernel.is_none() && stats.work > opt.max_work {
        return Sim::NotApplicable(match opt.gpu {
            None => format!("{:.3e} word operations, too many for the work limit of {:.3e}", stats.work, opt.max_work),
            Some(_) => format!("{:.3e} word operations, and {:.3e} on the GPU, too many for the work limits of {:.3e} and {:.3e}",
                               stats.work, full_work, opt.max_work, opt.max_gpu_work),
        });
    }
    if opt.gpu.is_some() && kernel.is_none() {
        stats.gpu = Some(if full_work > opt.max_gpu_work {
            format!("{:.3e} word operations on the GPU, over its work limit of {:.3e}; the CPU sweeps", full_work, opt.max_gpu_work)
        } else {
            format!("the CPU's sweep, about {:.2}s, is shorter than the GPU's start, about {:.2}s; the CPU sweeps", cpu_s, gpu_s)
        });
    }
    let nchunks = sweep.chunks();
    let found = AtomicBool::new(false);
    let timed_out = AtomicBool::new(false);
    let answer = AtomicU64::new(0);
    let next = AtomicU64::new(0);
    let tested = AtomicU64::new(0);
    // the GPU's sweep where it is asked for: (a pattern that passes, out of time, patterns tested, note)
    #[cfg(target_os = "macos")]
    let on_gpu = kernel.map(|k| gpu::sweep(&sweep, k, opt.deadline, false, gpu::DISPATCH_WORDS).map(|g| (g.found, g.timed_out, g.tested, g.note)));
    #[cfg(not(target_os = "macos"))]
    let on_gpu = kernel.map(|_| Err::<(Option<u64>, bool, f64, String), String>("no GPU sweep on this platform".into()));
    let on_gpu = match on_gpu {
        Some(Ok((pat, out_of_time, patterns, note))) => {
            if let Some(p) = pat {
                answer.store(p, Ordering::Relaxed);
                found.store(true, Ordering::Relaxed);
            }
            timed_out.store(out_of_time, Ordering::Relaxed);
            stats.gpu = Some(note);
            Some(patterns)
        }
        Some(Err(why)) => {
            if stats.work > opt.max_work {
                return Sim::NotApplicable(format!("no GPU sweep ({}), and {:.3e} word operations, too many for the work limit of {:.3e}",
                                                  why, stats.work, opt.max_work));
            }
            stats.gpu = Some(format!("no GPU sweep ({}); the CPU sweeps", why));
            None
        }
        None => None,
    };
    if on_gpu.is_none() {
    std::thread::scope(|sc| {
        for _ in 0..threads {
            let sweep = &sweep;
            let (found, timed_out, answer, next, tested) = (&found, &timed_out, &answer, &next, &tested);
            let deadline = opt.deadline;
            sc.spawn(move || {
                let mut st = SweepState::new(sweep);
                'chunks: loop {
                    let chunk = next.fetch_add(1, Ordering::Relaxed);
                    if chunk >= nchunks {
                        break;
                    }
                    let first = chunk << sweep.chunk_bits;
                    for blk in first..first + (1u64 << sweep.chunk_bits) {
                        let mut stop = (blk == first || blk & 0x3f == 0) && (found.load(Ordering::Relaxed) || timed_out.load(Ordering::Relaxed));
                        if let Some(d) = deadline {
                            if !stop && blk & 0x3f == 0 && Instant::now() >= d {
                                timed_out.store(true, Ordering::Relaxed);
                                stop = true;
                            }
                        }
                        if !stop {
                            let look = if blk == first {
                                st.start(blk);
                                true
                            } else {
                                st.step(blk)
                            };
                            if look {
                                let pass = st.passing();
                                if let Some(x) = pass.iter().position(|&m| m != 0) {
                                    answer.store(sweep.inputs_at(blk, x, pass[x].trailing_zeros()), Ordering::Relaxed);
                                    found.store(true, Ordering::Relaxed);
                                    stop = true;
                                }
                            }
                        }
                        if stop {
                            tested.fetch_add(blk - first, Ordering::Relaxed);
                            break 'chunks;
                        }
                    }
                    tested.fetch_add(1u64 << sweep.chunk_bits, Ordering::Relaxed);
                }
            });
        }
    });
    }
    stats.tested = on_gpu.unwrap_or(tested.load(Ordering::Relaxed) as f64 * (w as f64) * 64.0).min(stats.patterns);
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
                Rel::Table { v: vs, n, tt, .. } => {
                    let p = vs[..*n as usize].iter().position(|&x| x == v).unwrap();
                    let (out, args, t16, k) = table_gate(vs, *n as usize, tt, p);
                    if k <= 3 {
                        EsimGate::Lut { tt: t16 as u8, out, a: args[0], b: args[1], c: args[2], cls }
                    } else {
                        EsimGate::Lut4 { tt: t16, out, a: args[0], b: args[1], c: args[2], d: args[3], cls }
                    }
                }
            }
        }).collect();
        let cert = EsimCert { nv: nvars, consts: trail, inputs: inputs.clone(), gates, tests: check_cls };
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
            Rel::Table { v: vs, n, tt, .. } => {
                let p = vs[..*n as usize].iter().position(|&x| x == v).unwrap();
                let (_, args, t16, _) = table_gate(vs, *n as usize, tt, p);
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
                assert!(text.starts_with("esim 2 27 "));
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

    /// Words added one after the other to a constant, pinned at both ends,
    /// with `w` bits a word.  The first two words are given; word t is word
    /// t - 1 rotated left by three bits XOR word t - 2, one XOR gate a bit.
    /// State 0 is `iv`; state t + 1 is state t rotated left by one bit plus
    /// word t, modulo 2^w, a ripple-carry adder written as XOR, AND and OR
    /// gates.  Unit clauses pin state 0, state `rounds` (to `target`) and
    /// every bit of the first two words but the (word, bit) pairs in `free`.
    fn adder_chain(w: usize, iv: u64, first: [u64; 2], rounds: usize, free: &[(usize, usize)], target: u64) -> (usize, Vec<Vec<i32>>) {
        let mut nv = 0i32;
        let mut fresh = || {
            nv += 1;
            nv
        };
        let pin = |v: i32, b: bool| vec![if b { v } else { -v }];
        let mut cls: Vec<Vec<i32>> = Vec::new();
        let mut s: Vec<i32> = (0..w).map(|_| fresh()).collect();
        for (i, &v) in s.iter().enumerate() {
            cls.push(pin(v, iv >> i & 1 == 1));
        }
        let mut words: Vec<Vec<i32>> = Vec::new();
        for t in 0..rounds {
            let m: Vec<i32> = (0..w).map(|_| fresh()).collect();
            for (i, &v) in m.iter().enumerate() {
                if t >= 2 {
                    cls.extend(xor3(v, words[t - 1][(i + w - 3) % w], words[t - 2][i]));
                } else if !free.contains(&(t, i)) {
                    cls.push(pin(v, first[t] >> i & 1 == 1));
                }
            }
            let mut next = Vec::with_capacity(w);
            let mut carry = 0i32;
            for i in 0..w {
                let (a, b) = (s[(i + w - 1) % w], m[i]);
                let last = i + 1 == w;
                let p = fresh();
                cls.extend(xor3(p, a, b));
                let g = if last { 0 } else { fresh() };
                if !last {
                    cls.extend(and2(g, a, b));
                }
                if i == 0 {
                    next.push(p);
                    carry = g;
                } else {
                    let sum = fresh();
                    cls.extend(xor3(sum, p, carry));
                    next.push(sum);
                    if !last {
                        let (q, c) = (fresh(), fresh());
                        cls.extend(and2(q, p, carry));
                        cls.extend(and2(-c, -g, -q)); // c = g | q
                        carry = c;
                    }
                }
            }
            words.push(m);
            s = next;
        }
        for (i, &v) in s.iter().enumerate() {
            cls.push(pin(v, target >> i & 1 == 1));
        }
        (nv as usize, cls)
    }

    /// The last state of [`adder_chain`] for these first two words.
    fn adder_chain_state(w: usize, iv: u64, first: [u64; 2], rounds: usize) -> u64 {
        let mask = (1u64 << w) - 1;
        let rot = |x: u64, k: usize| ((x << k) | (x >> (w - k))) & mask;
        let mut words = vec![first[0] & mask, first[1] & mask];
        for t in 2..rounds {
            words.push(rot(words[t - 1], 3) ^ words[t - 2]);
        }
        words.iter().fold(iv & mask, |s, &m| (rot(s, 1) + m) & mask)
    }

    #[test]
    fn a_circuit_pinned_at_both_ends_is_read_from_its_constants() {
        let (w, iv, first, rounds) = (8usize, 0xA5u64, [0x3Cu64, 0x96], 6usize);
        let free = [(0usize, 1usize), (0, 2), (0, 5), (1, 2), (1, 3), (1, 6)];
        // every value the free bits can give the last state
        let image: Vec<u64> = (0..1u64 << free.len()).map(|x| {
            let mut f = first;
            for (j, &(t, i)) in free.iter().enumerate() {
                f[t] = f[t] & !(1 << i) | (x >> j & 1) << i;
            }
            adder_chain_state(w, iv, f, rounds)
        }).collect();
        let opt = SimOptions { max_inputs: free.len(), ..SimOptions::default() };
        // a state the free bits can give: a model, with as many inputs as there are free bits
        let (nv, cls) = adder_chain(w, iv, first, rounds, &free, image[19]);
        match solve(nv, &cls, &opt) {
            Sim::Sat { model, stats } => {
                assert!(model_satisfies(&model, &cls));
                assert!(stats.from_constants);
                assert_eq!(stats.inputs, free.len());
            }
            Sim::NotApplicable(why) => panic!("expected SAT, got: {}", why),
            _ => panic!("expected SAT"),
        }
        // a state they cannot give: no pattern passes, and the verified checker agrees
        let absent = (0..1u64 << w).find(|t| !image.contains(t)).unwrap();
        let (nv, cls) = adder_chain(w, iv, first, rounds, &free, absent);
        match solve(nv, &cls, &opt) {
            Sim::Exhausted { stats, cert } => {
                assert!(stats.from_constants);
                assert_eq!(stats.inputs, free.len());
                assert_eq!(cert.check_static(&cls), Ok(()));
                let mut text = Vec::new();
                cert.write(&mut text).unwrap();
                let parsed = certcheck::esim::parse_esim(std::str::from_utf8(&text).unwrap()).unwrap();
                assert!(certcheck::esim::check(&cls, &parsed));
            }
            Sim::NotApplicable(why) => panic!("expected exhaustion, got: {}", why),
            _ => panic!("expected exhaustion"),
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
    /// as XORs on four variables, a counter of the d_j made of table gates
    /// (functions of three variables) and AND/OR gates, and a unit clause for at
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
                        // the table gate s' = p | (d & q)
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
    fn table_gates_and_xors_on_four_variables() {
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
                    assert!(stats.table_gates > 0);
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
    fn table_gates_of_five_variables() {
        // A miter of two forms of a & majority(b, c, d).  The first is one table
        // gate on five variables, as in the datapath equivalence instances:
        // (-x | a), (-x | b | c), (-x | b | d), (-x | c | d),
        // (x | -a | -b | -c), (x | -a | -b | -d), (x | -a | -c | -d).
        // The second is a majority gate m and an AND gate y = a & m.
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
                assert!(stats.table_gates >= 2);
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
                assert!(flipped, "the table gate of x has four arguments");
                assert!(bad.check_static(&cls).is_err());
                let mut text = Vec::new();
                cert.write(&mut text).unwrap();
                assert!(String::from_utf8(text).unwrap().contains("\ng 4 "));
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

    /// xorshift64: the same circuits on every run.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: usize) -> usize {
            ((self.next() >> 11) % n as u64) as usize
        }
        fn flag(&mut self) -> u64 {
            if self.next() >> 17 & 1 == 1 { !0 } else { 0 }
        }
    }

    /// The parts of a sweep over signals in a random order: `n` inputs, a
    /// constant false and a constant true, `g` steps of every kind that read
    /// signals before them (half of the time one of the last few, half of
    /// the time any, so that some steps depend on few inputs and some on
    /// many), and `c` checks of every kind.
    struct Parts {
        nsig: usize,
        steps: Vec<Step>,
        luts: Vec<[u64; 8]>,
        checks: Vec<Check>,
        inputs: Vec<u32>,
        consts: Vec<(u32, bool)>,
    }

    fn random_parts(rng: &mut Rng, n: usize, g: usize, c: usize) -> Parts {
        let nsig = n + 2 + g;
        let mut name: Vec<u32> = (0..nsig as u32).collect(); // the signal of the i-th thing made
        for i in (1..nsig).rev() {
            name.swap(i, rng.below(i + 1));
        }
        let inputs = name[..n].to_vec();
        let consts = vec![(name[n], false), (name[n + 1], true)];
        let mut steps = Vec::new();
        let mut luts = Vec::new();
        for i in n + 2..nsig {
            let arg = |rng: &mut Rng| name[if rng.below(2) == 0 { i - 1 - rng.below(i.min(6)) } else { rng.below(i) }];
            let (out, a, b, c, d) = (name[i], arg(rng), arg(rng), arg(rng), arg(rng));
            steps.push(match rng.below(6) {
                0 => Step::Xor3 { out, a, b, k: rng.flag() },
                1 => Step::Xor2 { out, a, k: rng.flag() },
                2 => Step::And { out, a, ka: rng.flag(), b, kb: rng.flag(), ko: rng.flag() },
                3 => Step::Xor4 { out, a, b, c, k: rng.flag() },
                4 => Step::Lut { out, a, b, c, e: lut_words(rng.next() as u8) },
                _ => {
                    luts.push(lut_words(rng.next() as u8));
                    luts.push(lut_words(rng.next() as u8));
                    Step::Lut4 { out, a, b, c, d, t: luts.len() as u32 - 2 }
                }
            });
        }
        let mut checks = Vec::new();
        for _ in 0..c {
            let s = |rng: &mut Rng| name[rng.below(nsig)];
            checks.push(match rng.below(6) {
                0 => Check::Lit { s: s(rng), k: rng.flag() },
                1 => Check::Xor3 { a: s(rng), b: s(rng), c: s(rng), k: rng.flag() },
                2 => Check::Xor2 { a: s(rng), b: s(rng), k: rng.flag() },
                3 => Check::And { out: s(rng), ko: rng.flag(), a: s(rng), ka: rng.flag(), b: s(rng), kb: rng.flag() },
                _ => Check::Clause((0..2 + rng.below(4)).map(|_| (s(rng), rng.flag())).collect()),
            });
        }
        Parts { nsig, steps, luts, checks, inputs, consts }
    }

    impl Parts {
        fn sweep(&self, lw: usize, max_chunk_bits: usize, max_list_steps: usize) -> Sweep {
            Sweep::plan(self.nsig, self.steps.clone(), self.luts.clone(), self.checks.clone(), &self.inputs, self.consts.clone(), lw,
                        max_chunk_bits, max_list_steps)
        }

        /// Every signal's value at the inputs `pat` (input j at bit j), one step at a time.
        fn values(&self, pat: u64) -> Vec<bool> {
            let mut v = vec![false; self.nsig];
            for (j, &s) in self.inputs.iter().enumerate() {
                v[s as usize] = pat >> j & 1 == 1;
            }
            for &(s, b) in &self.consts {
                v[s as usize] = b;
            }
            // entry i of a table from its selection-tree words
            let entry = |e: &[u64; 8], i: usize| (if i % 2 == 0 { e[i] } else { e[i - 1] ^ e[i] }) != 0;
            for st in &self.steps {
                let at = |s: u32| v[s as usize];
                let (out, x) = match *st {
                    Step::Xor3 { out, a, b, k } => (out, at(a) ^ at(b) ^ (k != 0)),
                    Step::Xor2 { out, a, k } => (out, at(a) ^ (k != 0)),
                    Step::And { out, a, ka, b, kb, ko } => (out, ((at(a) ^ (ka != 0)) & (at(b) ^ (kb != 0))) ^ (ko != 0)),
                    Step::Xor4 { out, a, b, c, k } => (out, at(a) ^ at(b) ^ at(c) ^ (k != 0)),
                    Step::Lut { out, a, b, c, e } => (out, entry(&e, at(a) as usize + 2 * at(b) as usize + 4 * at(c) as usize)),
                    Step::Lut4 { out, a, b, c, d, t } => {
                        (out, entry(&self.luts[t as usize + at(d) as usize], at(a) as usize + 2 * at(b) as usize + 4 * at(c) as usize))
                    }
                };
                v[out as usize] = x;
            }
            v
        }

        fn passes(&self, v: &[bool]) -> bool {
            let at = |s: u32| v[s as usize];
            self.checks.iter().all(|ch| match ch {
                Check::Lit { s, k } => at(*s) ^ (*k != 0),
                Check::Clause(ls) => ls.iter().any(|&(s, k)| at(s) ^ (k != 0)),
                Check::Xor3 { a, b, c, k } => !(at(*a) ^ at(*b) ^ at(*c) ^ (*k != 0)),
                Check::Xor2 { a, b, k } => !(at(*a) ^ at(*b) ^ (*k != 0)),
                Check::And { out, ko, a, ka, b, kb } => (at(*out) ^ (*ko != 0)) == ((at(*a) ^ (*ka != 0)) & (at(*b) ^ (*kb != 0))),
            })
        }
    }

    #[test]
    fn a_block_has_every_signal_at_its_patterns() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for trial in 0..60 {
            let n = [0, 1, 3, 5, 6, 7, 8, 9, 10, 11][trial % 10];
            let (g, c) = (20 + rng.below(40), rng.below(6));
            let parts = random_parts(&mut rng, n, g, c);
            for lw in 0..=3 {
                if lw > 0 && 6 + lw > n {
                    continue;
                }
                let sw = parts.sweep(lw, 10, usize::MAX);
                assert_eq!(sw.block_inputs.len() + sw.outer.len(), n);
                let mut st = SweepState::new(&sw);
                let mut seen = vec![false; 1 << n];
                let mut passing = 0;
                for blk in 0..1u64 << sw.outer.len() {
                    st.start(blk);
                    for x in 0..sw.w {
                        for bit in 0..64u32 {
                            let pass = st.passing()[x] >> bit & 1 == 1;
                            if sw.valid >> bit & 1 == 0 {
                                assert!(!pass, "a pattern that is not an input pattern passes");
                                continue;
                            }
                            // each input pattern is at one place
                            let pat = sw.inputs_at(blk, x, bit);
                            assert!(!std::mem::replace(&mut seen[pat as usize], true));
                            let v = parts.values(pat);
                            for s in 0..parts.nsig {
                                assert_eq!(st.sig[s * sw.w + x] >> bit & 1 == 1, v[s], "trial {trial} lw {lw} block {blk} signal {s}");
                            }
                            assert_eq!(pass, parts.passes(&v), "trial {trial} lw {lw} block {blk}");
                            passing += pass as usize;
                        }
                    }
                }
                assert!(seen.iter().all(|&b| b));
                // with no checks every pattern passes
                assert!(c > 0 || passing == 1 << n);
            }
        }
    }

    #[test]
    fn going_to_the_next_block_gives_what_starting_at_it_does() {
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        let (mut saved, mut cut_short) = (0, 0);
        for trial in 0..48 {
            let n = 7 + trial % 6;
            let (g, c) = (30 + rng.below(60), 1 + rng.below(8));
            let parts = random_parts(&mut rng, n, g, c);
            for lw in 0..=2 {
                if 6 + lw >= n {
                    continue;
                }
                // chunks of every length, and at the end chunks cut short by a limit on the lists of steps
                let whole = parts.sweep(lw, 10, usize::MAX);
                let lists: Vec<usize> = whole.by_input.iter().map(|l| l.len()).collect();
                let limit = lists.iter().sum::<usize>() * 2 / 3;
                for (max_chunk_bits, max_list_steps) in [(0, usize::MAX), (1, usize::MAX), (2, usize::MAX), (3, usize::MAX), (10, usize::MAX), (10, limit)] {
                    let sw = parts.sweep(lw, max_chunk_bits, max_list_steps);
                    let (blocks, chunk) = (1u64 << sw.outer.len(), 1u64 << sw.chunk_bits);
                    if max_list_steps == usize::MAX {
                        assert_eq!(sw.chunk_bits, max_chunk_bits.min(sw.outer.len()));
                    } else {
                        // as many lists as fit under the limit, and no more
                        assert_eq!(sw.chunk_bits, (0..=lists.len()).rev().find(|&k| lists[..k].iter().sum::<usize>() <= limit).unwrap());
                        cut_short += (sw.chunk_bits < whole.chunk_bits) as usize;
                    }
                    assert_eq!(sw.chunks() * chunk, blocks);
                    // the chunks in an order of their own, as threads take them
                    let mut chunks: Vec<u64> = (0..sw.chunks()).collect();
                    for i in (1..chunks.len()).rev() {
                        chunks.swap(i, rng.below(i + 1));
                    }
                    let mut st = SweepState::new(&sw);
                    let fresh = SweepState::new(&sw);
                    let once: usize = sw.fixed + sw.groups[..sw.fixed_groups].iter().map(|r| r.len()).sum::<usize>();
                    let mut evaluated = once;
                    for &r in &chunks {
                        for blk in r * chunk..(r + 1) * chunk {
                            let before = st.passing().to_vec();
                            let look = if blk == r * chunk {
                                st.start(blk);
                                evaluated += sw.steps.len() + sw.checks.len() - once;
                                true
                            } else {
                                let c = blk.trailing_zeros() as usize;
                                evaluated += sw.by_input[c].len() + sw.groups[sw.from[c]..].iter().map(|r| r.len()).sum::<usize>();
                                st.step(blk)
                            };
                            let mut direct = SweepState { sw: &sw, sig: fresh.sig.clone(), pass: fresh.pass.clone(), gray: 0 };
                            direct.start(blk);
                            assert_eq!(st.gray, direct.gray);
                            assert!(st.sig == direct.sig, "trial {trial} lw {lw} chunks of {chunk}: block {blk}");
                            assert!(st.pass == direct.pass, "trial {trial} lw {lw} chunks of {chunk}: block {blk}");
                            assert!(look || st.passing() == &before[..]);
                        }
                    }
                    // the work is what was evaluated, and no more than every step and check on every block
                    assert_eq!(sw.work(1), (evaluated * sw.w) as f64);
                    let full = blocks as usize * (sw.steps.len() + sw.checks.len());
                    assert!(evaluated <= full);
                    saved += (max_chunk_bits == 10 && evaluated < full) as usize;
                }
            }
        }
        assert!(saved > 20, "going from block to block saves work on most of these circuits");
        assert!(cut_short > 20, "the limit on the lists of steps shortens the chunks of most of them");
    }

    /// A formula with one model, on 18 inputs x, so that with rows of 16 words
    /// eight inputs are outer, and with rows of 128 five: t = x_a ^ x_b
    /// for every pair, u = t & x_c for every pair and other input, v = u ^ u'
    /// for neighbours and z = v ^ v' for neighbours.  Each x_i is forced to bit i of `target`
    /// by 32 clauses of six literals: it, with every choice of signs on five
    /// other inputs.  Unit propagation and the gate reader make nothing of
    /// those.  A variable in `flip` is forced the other way as well.
    /// Returns the formula and its model without the flips.
    fn planted(target: u32, flip: &[i32]) -> (usize, Vec<Vec<i32>>, Vec<bool>) {
        let n = 18usize;
        let mut val: Vec<bool> = (0..n).map(|i| target >> i & 1 == 1).collect();
        let mut cls: Vec<Vec<i32>> = Vec::new();
        let x = |i: usize| (i % n) as i32 + 1;
        let mut us: Vec<i32> = Vec::new();
        for a in 0..n {
            for b in a + 1..n {
                let t = val.len() as i32 + 1;
                cls.extend(xor3(t, x(a), x(b)));
                val.push(val[a] ^ val[b]);
                for c in (0..n).filter(|&c| c != a && c != b) {
                    let u = val.len() as i32 + 1;
                    cls.extend(and2(u, t, x(c)));
                    val.push(val[t as usize - 1] & val[c]);
                    us.push(u);
                }
            }
        }
        for _ in 0..2 {
            let mut next: Vec<i32> = Vec::new();
            for pair in us.chunks_exact(2) {
                let v = val.len() as i32 + 1;
                cls.extend(xor3(v, pair[0], pair[1]));
                val.push(val[pair[0] as usize - 1] ^ val[pair[1] as usize - 1]);
                next.push(v);
            }
            us = next;
        }
        let mut force = |l: i32, from: usize| {
            for signs in 0..32u32 {
                let mut c = vec![l];
                c.extend((0..5).map(|k| if signs >> k & 1 == 1 { -x(from + k) } else { x(from + k) }));
                cls.push(c);
            }
        };
        for i in 0..n {
            force(if val[i] { x(i) } else { -x(i) }, i + 1);
        }
        for &v in flip {
            let i = v as usize - 1;
            force(if val[i] { -v } else { v }, i + 1);
        }
        (val.len(), cls, val)
    }

    #[test]
    fn finds_the_one_model_wherever_it_is() {
        let mut rng = Rng(0xA076_1D64_78BD_642F);
        let mut targets: Vec<u32> = vec![0, (1 << 18) - 1, 1, 1 << 17, 0x2AAAA, 0x15555];
        targets.extend((0..4).map(|_| rng.below(1 << 18) as u32));
        for (i, &target) in targets.iter().enumerate() {
            let (nv, cls, want) = planted(target, &[]);
            assert!(model_satisfies(&want, &cls));
            let opt = SimOptions { threads: 1 + 2 * (i % 2), row_log2: [4, 7][i / 2 % 2], ..SimOptions::default() };
            match solve(nv, &cls, &opt) {
                Sim::Sat { model, stats } => {
                    assert_eq!(stats.inputs, 18);
                    assert!(model == want, "target {target:#x}");
                    // it is a sweep of more than one block, and of fewer word operations than
                    // every gate on every block
                    assert!(stats.work < stats.full_work);
                }
                _ => panic!("expected SAT"),
            }
        }
    }

    #[test]
    fn the_checker_agrees_when_no_pattern_passes() {
        // an input forced both ways: no model
        let (nv, cls, _) = planted(0x1_2F85, &[7]);
        // Rows of 16 and of 128 words; of 64, because 128 for each of the 4,455 signals are
        // over 3 MiB; and of 32, the least, where 64 are over 1 MiB.
        let mib = 1usize << 20;
        assert!(nv == 4455 && nv * 128 * 8 > 3 * mib && nv * 64 * 8 <= 3 * mib && nv * 32 * 8 > mib);
        for (threads, row_log2, block_bytes, words) in [(1, 4, 4 * mib, 16), (3, 4, 4 * mib, 16), (1, 7, 16 * mib, 128), (3, 7, 16 * mib, 128),
                                                         (1, 7, 3 * mib, 64), (1, 7, mib, 32), (1, 4, mib, 16)] {
            match solve(nv, &cls, &SimOptions { threads, row_log2, block_bytes, ..SimOptions::default() }) {
                Sim::Exhausted { stats, cert } => {
                    assert_eq!(stats.inputs, 18);
                    assert_eq!(stats.row_words, words);
                    assert_eq!(stats.tested, stats.patterns);
                    let mut text = Vec::new();
                    cert.write(&mut text).unwrap();
                    let parsed = certcheck::esim::parse_esim(std::str::from_utf8(&text).unwrap()).unwrap();
                    // the verified checker's own sweep
                    assert!(certcheck::esim::check(&cls, &parsed));
                }
                _ => panic!("expected exhaustion"),
            }
        }
        // Without the last clause, which forces variable 7 the other way where variables 8
        // to 12 are true, as they are here, the model is back.
        let (nv, mut cls, want) = planted(0x1_2F85, &[7]);
        cls.pop();
        match solve(nv, &cls, &SimOptions::default()) {
            Sim::Sat { model, .. } => assert!(model == want),
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn the_work_limit_is_on_the_word_operations_of_the_sweep() {
        let (nv, cls, _) = planted(0x1_2F85, &[7]);
        let stats = match solve(nv, &cls, &SimOptions::default()) {
            Sim::Exhausted { stats, .. } => stats,
            _ => panic!("expected exhaustion"),
        };
        assert!(stats.work < stats.full_work);
        // A limit at the sweep's count, or between it and the count with every gate on
        // every block, admits the sweep; one just below its count does not.
        for (max_work, swept) in [(stats.work, true), ((stats.work + stats.full_work) / 2.0, true), (stats.work * 0.999, false)] {
            match solve(nv, &cls, &SimOptions { max_work, ..SimOptions::default() }) {
                Sim::Exhausted { stats: again, .. } => assert!(swept && again.work == stats.work),
                Sim::NotApplicable(why) => assert!(!swept && why.contains("work limit"), "{why}"),
                _ => panic!("expected exhaustion or a decline"),
            }
        }
    }

    /// The default work limit is `WORK_PER_SECOND` for each second of the
    /// time limit and each thread; no time limit counts as 5000 s, and no
    /// threads as one.  The two `quad_res` sweeps of the scored 2026 list,
    /// 2.48e12 and 5.79e12 word operations, are within it at 5000 s.
    #[test]
    fn the_default_work_limit_is_the_rate_times_the_time_limit_and_the_threads() {
        assert_eq!(default_max_work(5000, 1), 6.25e12);
        assert_eq!(default_max_work(0, 1), default_max_work(DEFAULT_TIME_LIMIT_SECS, 1));
        assert_eq!(default_max_work(60, 4), 4.0 * WORK_PER_SECOND * 60.0);
        assert_eq!(default_max_work(60, 0), default_max_work(60, 1));
        assert_eq!(SimOptions::default().max_work, default_max_work(0, 1));
        assert!(5.79e12 <= default_max_work(5000, 1) && 5.79e12 > 1.0e12);
    }

    /// Every pattern of random circuits passes on the GPU, with either
    /// kernel, exactly where a scalar evaluation passes it, and each input
    /// pattern is at one place.  Up to 12 inputs, in one dispatch, and in
    /// dispatches of 4 words.  Without the masks the sweep stops at a
    /// pattern that passes, or says none does.
    #[cfg(target_os = "macos")]
    #[test]
    fn the_gpu_kernels_pass_the_patterns_that_pass() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        for trial in 0..32 {
            let n = [0, 1, 4, 5, 6, 7, 9, 12][trial % 8];
            let (g, c) = (20 + rng.below(60), rng.below(5));
            let parts = random_parts(&mut rng, n, g, c);
            let sw = parts.sweep(if n >= 7 { 1 } else { 0 }, 10, usize::MAX);
            for (kernel, max_words) in [(GpuKernel::Interpreted, gpu::DISPATCH_WORDS), (GpuKernel::Compiled, gpu::DISPATCH_WORDS),
                                        (GpuKernel::Interpreted, 4), (GpuKernel::Compiled, 4)] {
                let r = match gpu::sweep(&sw, kernel, None, true, max_words) {
                    Ok(r) => r,
                    Err(why) if why == "no Metal device" => {
                        eprintln!("no Metal device: the GPU is not tested");
                        return;
                    }
                    Err(why) => panic!("trial {trial} {kernel:?}: {why}"),
                };
                let lb = r.lane_bits;
                let mut seen = vec![false; 1 << n];
                let mut passing = 0;
                for (w, &m) in r.masks.as_ref().unwrap().iter().enumerate() {
                    for bit in 0..1u64 << lb {
                        let p = (w as u64) << lb | bit;
                        let pass = m >> bit & 1 == 1;
                        if p >= 1 << n {
                            assert!(!pass, "a pattern that is not an input pattern passes");
                            continue;
                        }
                        let pat = gpu::caller_pattern(&sw, p);
                        assert!(!std::mem::replace(&mut seen[pat as usize], true));
                        assert_eq!(pass, parts.passes(&parts.values(pat)), "trial {trial} {kernel:?} pattern {pat:#x}");
                        passing += pass as usize;
                    }
                }
                assert!(seen.iter().all(|&b| b));
                assert!(c > 0 || passing == 1 << n);
                let first = gpu::sweep(&sw, kernel, None, false, max_words).unwrap();
                assert!(!first.timed_out && first.masks.is_none());
                match first.found {
                    Some(pat) => assert!(parts.passes(&parts.values(pat)), "trial {trial} {kernel:?} pattern {pat:#x}"),
                    None => assert_eq!(passing, 0, "trial {trial} {kernel:?}"),
                }
            }
        }
    }

    /// With `gpu_only_if_faster`, a sweep that one thread makes faster than
    /// the GPU starts is made on the CPU, and the note says so.
    #[test]
    fn a_small_sweep_stays_on_the_cpu() {
        let (nv, cls, want) = planted(0x2AAAA, &[]);
        match solve(nv, &cls, &SimOptions { gpu: Some(GpuKernel::Compiled), ..SimOptions::default() }) {
            Sim::Sat { model, stats } => {
                assert!(model == want);
                assert!(stats.gpu.as_deref().is_some_and(|g| g.contains("shorter than the GPU's start")), "{:?}", stats.gpu);
            }
            _ => panic!("expected SAT"),
        }
        assert!(gpu_is_faster(5.7e10, 1, 3051).0 && !gpu_is_faster(2.3e8, 1, 922).0 && !gpu_is_faster(3.7e7, 1, 69510).0);
    }

    /// Through `solve`: the GPU sweep finds the one model wherever it is, and
    /// where there is none it gives the CPU sweep's certificate.
    #[cfg(target_os = "macos")]
    #[test]
    fn the_gpu_sweep_finds_the_model_or_gives_the_cpus_certificate() {
        let on_gpu = |stats: &SimStats| stats.gpu.as_deref().is_some_and(|g| g.starts_with("GPU "));
        for kernel in [GpuKernel::Interpreted, GpuKernel::Compiled] {
            let opt = SimOptions { gpu: Some(kernel), gpu_only_if_faster: false, ..SimOptions::default() };
            for target in [0u32, (1 << 18) - 1, 1 << 17, 0x2AAAA, 0x1_2F85] {
                let (nv, cls, want) = planted(target, &[]);
                match solve(nv, &cls, &opt) {
                    Sim::Sat { model, stats } => {
                        if stats.gpu.as_deref() == Some("no GPU sweep (no Metal device); the CPU sweeps") {
                            eprintln!("no Metal device: the GPU is not tested");
                            return;
                        }
                        assert!(on_gpu(&stats), "{:?}", stats.gpu);
                        assert!(model == want, "{kernel:?} target {target:#x}");
                    }
                    _ => panic!("expected SAT"),
                }
            }
            let (nv, cls, _) = planted(0x1_2F85, &[7]);
            match (solve(nv, &cls, &SimOptions::default()), solve(nv, &cls, &opt)) {
                (Sim::Exhausted { cert: on_cpu, stats: cpu }, Sim::Exhausted { cert, stats }) => {
                    assert!(cpu.gpu.is_none() && on_gpu(&stats), "{:?}", stats.gpu);
                    assert_eq!(stats.tested, stats.patterns);
                    assert!(cert == on_cpu);
                }
                _ => panic!("expected exhaustion"),
            }
        }
    }
}

//! XOR-recovery + GF(2) Gaussian-elimination preprocessing.
//!
//! Many "hard for resolution" instances are, underneath, pure systems
//! of XOR (parity) constraints: random mod-2 systems, Urquhart/Tseitin
//! formulas, the `x1`/`x2` family.  A k-XOR  `x1 ⊕ … ⊕ xk = b`  expands
//! to `2^(k-1)` clauses of length k in CNF, and *resolution* — hence
//! both plain CDCL and this matrix method — provably needs exponential
//! time to refute them (Urquhart 1987).  But the system is LINEAR over
//! GF(2): recover the XORs and Gaussian-eliminate, and the formula is
//! decided in polynomial time.  This is the CryptoMiniSat trick.
//!
//! Pipeline:
//!   1. [`recover_xors`] — find clause groups that encode an XOR.  A
//!      genuine k-XOR appears as exactly `2^(k-1)` length-k clauses over
//!      one variable set, all with the same negation parity.  Instances
//!      are shuffled, so we group by variable SET, not clause order.
//!   2. [`solve_xor_system`] — build the GF(2) matrix, row-reduce, and:
//!        * `Unsat` — a `0 = 1` row.  Each recovered XOR is *equivalent*
//!          to the clauses it consumed, so an inconsistent XOR subset
//!          ⇒ the whole formula is UNSAT.  Sound by recovery-exactness.
//!        * `Sat(model)` — every clause was consumed (a PURE-XOR
//!          formula) and the system is consistent; back-substitution
//!          yields a model, which is re-checked against the original
//!          clauses before returning (a recovery bug can then only
//!          degrade to `Indeterminate`, never an unsound SAT).
//!        * `Indeterminate` — non-XOR clauses remain (a mixed formula);
//!          the caller falls through to the matrix search.  Forcing the
//!          GE-derived units into the residual is a future extension.
//!
//! Two extensions (2026-11-28, for the "two-trees" family of SAT
//! Competition 2026):
//!   * an XOR on three variables is also recovered when one of its four
//!     clauses is missing and a clause on two of that clause's literals is
//!     there instead.  The formula still implies the XOR; the shorter
//!     clause says more and is not consumed.
//!   * a mixed formula whose variables all lie in the XOR system, and whose
//!     system leaves at most 2^20 solutions, is decided SAT by trying them
//!     against every clause.
//!
//! A third extension (2026-12-23, for the even-colouring formulas `ecgrid`
//! of the anniversary set of 2022): [`implied_xors4`] recovers an XOR on
//! four variables that no clause spells out, where the clauses on three of
//! the four exclude every assignment of one parity.  Those clauses say more
//! than the XOR and are not consumed.

#![allow(clippy::needless_range_loop)]

use std::collections::HashMap;

/// An XOR constraint `vars[0] ⊕ vars[1] ⊕ … = rhs` (vars 1-indexed).
#[derive(Debug, Clone, PartialEq)]
pub struct XorConstraint {
    pub vars: Vec<u32>,
    pub rhs: bool,
}

/// Outcome of the XOR/GE pre-pass.
#[derive(Debug)]
pub enum XorGaussResult {
    /// The formula is UNSAT.  `by_bcp = false`: the recovered XOR system
    /// itself is GF(2)-inconsistent (certifiable by a GN21 parity proof).
    /// `by_bcp = true`: the formula's units / GE-forced units propagate to
    /// a conflict — plain unit propagation refutes it (certifiable by a
    /// single `rup >= 1`).
    Unsat { by_bcp: bool },
    /// Pure-XOR formula, satisfiable; `model[i]` is the value of var i+1.
    Sat(Vec<bool>),
    /// Mixed formula partially simplified: the GE-forced units (and
    /// their BCP cascade) were eliminated.  The caller searches
    /// `clauses` and then reconstructs the full model by overwriting
    /// each var that has `forced[v-1] = Some(b)`.
    Simplified {
        clauses: Vec<Vec<i32>>,
        forced: Vec<Option<bool>>, // forced[v-1] = Some(value) for var v
        recovered: usize,
        forced_count: usize,
    },
    /// Couldn't decide or simplify (no XORs / no forced units).
    Indeterminate { recovered: usize, consumed: usize, total: usize },
}

/// Largest XOR arity we try to recover.  `2^(k-1)` clauses per XOR, so
/// k=20 already implies 0.5M clauses; bigger groups are left as CNF.
const MAX_XOR_ARITY: usize = 20;

/// Recover XOR constraints from `clauses`.  Returns the constraints and
/// a per-clause flag marking whether it was consumed by some XOR.  The
/// constraints come in the order of the first clause of each, so one
/// formula gives one list.
pub fn recover_xors(clauses: &[Vec<i32>]) -> (Vec<XorConstraint>, Vec<bool>) {
    // Group clause indices by their variable SET (sorted abs lits).
    // Only "clean" clauses qualify: arity within cap, no repeated
    // variable (which also rejects a tautological `x ∨ ¬x`).
    let mut groups: HashMap<Vec<u32>, Vec<usize>> = HashMap::new();
    for (ci, cl) in clauses.iter().enumerate() {
        if cl.is_empty() || cl.len() > MAX_XOR_ARITY {
            continue;
        }
        let mut vars: Vec<u32> = cl.iter().map(|&l| l.unsigned_abs()).collect();
        vars.sort_unstable();
        if vars.windows(2).any(|w| w[0] == w[1]) {
            continue;
        }
        groups.entry(vars).or_default().push(ci);
    }

    // Each XOR with the number of the first clause of its group.
    let mut xors: Vec<(usize, XorConstraint)> = Vec::new();
    let mut consumed = vec![false; clauses.len()];
    // The clauses of two literals, for the three-variable XORs with one
    // clause subsumed (built only if some group can use it).
    let mut pairs: Option<std::collections::HashSet<(i32, i32)>> = None;

    for (vars, idxs) in &groups {
        let k = vars.len();
        let need = 1usize << (k - 1); // 2^(k-1) clauses for a complete k-XOR
        if idxs.len() < need && !(k == 3 && idxs.len() >= 3) {
            continue; // not enough clauses to complete even one XOR
        }
        let pos: HashMap<u32, usize> =
            vars.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        // Bucket DISTINCT clauses by negation parity.  Each clause is
        // identified by the bitmask of which vars it negates.
        let mut by_parity: [HashMap<u32, usize>; 2] = [HashMap::new(), HashMap::new()];
        for &ci in idxs {
            let mut mask: u32 = 0;
            let mut negs = 0usize;
            for &l in &clauses[ci] {
                let p = pos[&l.unsigned_abs()];
                if l < 0 {
                    mask |= 1u32 << p;
                    negs += 1;
                }
            }
            by_parity[negs & 1].entry(mask).or_insert(ci);
        }
        // A parity bucket with exactly 2^(k-1) DISTINCT clauses contains
        // every violating assignment of that parity ⇒ a complete k-XOR.
        // Negation-parity p ⇒ rhs b = 1 ⊕ p.  (Both buckets full ⇒ two
        // contradictory XORs over the same vars ⇒ GE finds UNSAT.)
        for p in 0..2 {
            let mut complete = by_parity[p].len() == need;
            if !complete && k == 3 && by_parity[p].len() == 3 {
                // the one clause of this parity that is missing, and whether
                // a clause on two of its literals subsumes it
                let set = pairs.get_or_insert_with(|| {
                    clauses.iter().filter(|c| c.len() == 2).map(|c| (c[0].min(c[1]), c[0].max(c[1]))).collect()
                });
                for mask in 0..8u32 {
                    if mask.count_ones() as usize & 1 != p || by_parity[p].contains_key(&mask) {
                        continue;
                    }
                    let lit = |i: usize| if mask >> i & 1 == 1 { -(vars[i] as i32) } else { vars[i] as i32 };
                    complete = [(0, 1), (0, 2), (1, 2)].iter().any(|&(i, j)| {
                        let (a, b) = (lit(i), lit(j));
                        set.contains(&(a.min(b), a.max(b)))
                    });
                }
            }
            if complete {
                xors.push((idxs[0], XorConstraint {
                    vars: vars.clone(),
                    rhs: (1 ^ p) != 0,
                }));
                for &ci in by_parity[p].values() {
                    consumed[ci] = true;
                }
            }
        }
    }
    // The XORs in the order of the first clause of each.  The table's own
    // order changes from run to run, and the work of the elimination, which
    // depends on the order of its rows, would change with it.  Only the XORs
    // are sorted, not the groups: a formula can have millions of groups and
    // a few XORs.  The sort keeps the two XORs of one group in their order.
    xors.sort_by_key(|x| x.0);
    (xors.into_iter().map(|x| x.1).collect(), consumed)
}

/// [`implied_xors4`] tries the sets of three variables that share their two
/// smallest variables in pairs, and only where at most this many share
/// them.  "Exactly two of four" has two such sets, and four where two
/// vertices of an even colouring share two edges.  Pigeonhole-type formulas
/// have many more, and all their pairs fail: `tph20` has 213,200 sets and
/// 2.0 million pairs, 0.38 s of processor time without this limit
/// (measured 2026-12-23), and 7,300 pairs with it.
const IMPLIED_RUN_MAX: usize = 4;

/// The XORs on four variables that clauses on three of them imply.
///
/// A clause on three of four variables excludes two assignments of the
/// four, one of each parity.  Where such clauses exclude all eight
/// assignments of one parity, every model of the formula has the other
/// parity on the four variables: the XOR holds, and no clause has all four.
/// "Exactly two of a, b, c, d" in its direct encoding is the case this is
/// for: the four clauses of three positive literals exclude the assignments
/// with one true variable or none, the four clauses of three negative
/// literals those with three or four, so the sum of the four is even.
///
/// The candidates are the sets {a, b, c, d}, a < b < c < d, whose four
/// subsets of three variables each carry a clause.  In the sorted list of
/// those subsets (a, b, c) and (a, b, d) lie in the run that starts with
/// (a, b), so each pair of one run is a candidate once (a, c, d) and
/// (b, c, d) are found.  A run of more than [`IMPLIED_RUN_MAX`] sets is
/// left out, which keeps the search linear in the number of sets.  The
/// result depends only on the clauses, so [`crate::parity_pbp`] recovers
/// the same XORs.
///
/// `Profile::xor_possible` stays necessary for the stage: such an XOR needs
/// eight clauses of three literals, one for each assignment it excludes,
/// and of eight clauses four have one parity of negations.
pub fn implied_xors4(clauses: &[Vec<i32>]) -> Vec<XorConstraint> {
    // The sets of three variables, each with the assignments that its
    // clauses exclude: bit p of the mask stands for the assignment that
    // makes the i-th variable of the set true where bit i of p is set.  A
    // clause excludes the assignment that makes its negated variables true.
    let mut keyed: Vec<([u32; 3], u8)> = Vec::new();
    for cl in clauses {
        if cl.len() != 3 {
            continue;
        }
        let mut ls = [cl[0], cl[1], cl[2]];
        ls.sort_unstable_by_key(|l| l.unsigned_abs());
        let vs = [ls[0].unsigned_abs(), ls[1].unsigned_abs(), ls[2].unsigned_abs()];
        if vs[0] == vs[1] || vs[1] == vs[2] {
            continue; // a variable twice
        }
        let p = (ls[0] < 0) as u8 | ((ls[1] < 0) as u8) << 1 | ((ls[2] < 0) as u8) << 2;
        keyed.push((vs, 1 << p));
    }
    keyed.sort_unstable();
    let mut sets: Vec<[u32; 3]> = Vec::new();
    let mut masks: Vec<u8> = Vec::new();
    for (vs, m) in keyed {
        if sets.last() == Some(&vs) {
            *masks.last_mut().unwrap() |= m;
        } else {
            sets.push(vs);
            masks.push(m);
        }
    }

    let find = |t: [u32; 3]| sets.binary_search(&t).ok();
    // the assignments of four variables with an odd number of true ones
    let odd: u16 = (0..16u32).filter(|m| m.count_ones() & 1 == 1).fold(0, |s, m| s | 1 << m);
    let mut xors = Vec::new();
    let mut i = 0;
    while i < sets.len() {
        let [a, b, _] = sets[i];
        let mut j = i + 1;
        while j < sets.len() && sets[j][0] == a && sets[j][1] == b {
            j += 1;
        }
        // the pairs of the run i..j, or none where the run is too long
        let end = if j - i <= IMPLIED_RUN_MAX { j } else { i };
        for x in i..end {
            for y in x + 1..end {
                let (c, d) = (sets[x][2], sets[y][2]);
                let Some(acd) = find([a, c, d]) else { continue };
                let Some(bcd) = find([b, c, d]) else { continue };
                // The assignments of (a, b, c, d) that the clauses exclude.
                // A set of three leaves out the variable at position q of
                // the four; each of its assignments is two of the four's.
                let mut excluded = 0u16;
                for (t, q) in [(x, 3u32), (y, 2), (acd, 1), (bcd, 0)] {
                    for p in 0..8u16 {
                        if masks[t] >> p & 1 == 1 {
                            let m = (p & ((1 << q) - 1)) | (p >> q) << (q + 1);
                            excluded |= 1 << m | 1 << (m | 1 << q);
                        }
                    }
                }
                // rhs false, an even sum: every odd assignment is excluded
                for (rhs, wrong) in [(false, odd), (true, !odd)] {
                    if excluded & wrong == wrong {
                        xors.push(XorConstraint { vars: vec![a, b, c, d], rhs });
                    }
                }
            }
        }
        i = j;
    }
    xors
}

/// Reduced XOR system after Gaussian elimination (RREF).
struct Reduced {
    rows: Vec<(Vec<u64>, bool)>,
    /// 1-indexed pivot variable for pivot row `i` (`i < pivot_var.len()`).
    pivot_var: Vec<u32>,
    /// A `0 = 1` row was found.
    unsat: bool,
}

impl Reduced {
    /// Variables forced to a constant by the XOR system: pivot rows
    /// whose coefficient bitset has a single bit (the pivot itself, no
    /// free variables) — so the pivot equals its row's rhs.  These are
    /// linear consequences plain BCP cannot derive.
    fn forced_units(&self) -> Vec<(u32, bool)> {
        let mut out = Vec::new();
        for (i, &v) in self.pivot_var.iter().enumerate() {
            let (c, rhs) = &self.rows[i];
            if c.iter().map(|w| w.count_ones()).sum::<u32>() == 1 {
                out.push((v, *rhs));
            }
        }
        out
    }

    /// Full model for a PURE-XOR formula: free vars false, each pivot
    /// var takes its row's rhs (after RREF, free vars are 0).
    fn pure_model(&self, nvars: usize) -> Vec<bool> {
        let mut m = vec![false; nvars];
        for (i, &v) in self.pivot_var.iter().enumerate() {
            m[(v - 1) as usize] = self.rows[i].1;
        }
        m
    }
}

/// A one-to-one scramble of 64 bits: the mixing step of the SplitMix64
/// generator.
fn scramble(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Gaussian-eliminate the XOR system over GF(2) (reduced row echelon).
///
/// The rows are the XORs in a fixed scrambled order, not in the order of
/// `xors`.  The reduced system is the same for every order of the rows.  The
/// work is not: the pivot of a column is the first row that has it, and the
/// rows that it is added to take its other variables.
///
/// Measured on 24 December 2026 on the 40 formulas on which the stage took
/// longest and answered nothing (doc/competition/hash_tables_2026-12-24), a
/// run of the Cook prover and this stage each time.  Until then the rows
/// were in the order of a hash table, which changes from run to run.
/// Against that order the run executed 18% more instructions with the rows
/// in the order of the clauses, and 2.7 times as many on one formula.  In
/// the order of the variables it executed 20% more, and 5.0 times as many
/// on one.  In a scrambled order it executed 0.5% more.
fn gauss(nvars: usize, xors: &[XorConstraint]) -> Reduced {
    let words = nvars / 64 + 1;
    let mut order: Vec<usize> = (0..xors.len()).collect();
    order.sort_unstable_by_key(|&i| scramble(i as u64));
    // Each row = (coefficient bitset over vars, rhs bit).  Bit v-1 ↔ var v.
    let mut rows: Vec<(Vec<u64>, bool)> = order
        .iter()
        .map(|&i| {
            let x = &xors[i];
            let mut c = vec![0u64; words];
            for &v in &x.vars {
                let b = (v - 1) as usize;
                c[b / 64] |= 1u64 << (b % 64);
            }
            (c, x.rhs)
        })
        .collect();

    let mut pivot_var: Vec<u32> = Vec::new();
    let mut pr = 0usize; // next free pivot row
    for col in 0..nvars {
        if pr >= rows.len() {
            break;
        }
        let w = col / 64;
        let bit = 1u64 << (col % 64);
        let Some(sel) = (pr..rows.len()).find(|&r| rows[r].0[w] & bit != 0) else {
            continue;
        };
        rows.swap(pr, sel);
        let pivot = rows[pr].clone();
        for r in 0..rows.len() {
            if r != pr && rows[r].0[w] & bit != 0 {
                for i in 0..words {
                    rows[r].0[i] ^= pivot.0[i];
                }
                rows[r].1 ^= pivot.1;
            }
        }
        pivot_var.push((col + 1) as u32);
        pr += 1;
    }

    let unsat = rows.iter().any(|(c, rhs)| *rhs && c.iter().all(|&w| w == 0));
    Reduced { rows, pivot_var, unsat }
}

/// A model of a mixed formula from a consistent XOR system with few
/// solutions: where every variable of the formula lies in the system, its
/// solutions are tried against every clause.  `None` when that does not
/// apply or no solution passes (which shows the formula unsatisfiable, but
/// is not a certificate, so nothing is claimed).
fn try_few_solutions(nvars: usize, clauses: &[Vec<i32>], xors: &[XorConstraint], red: &Reduced) -> Option<Vec<bool>> {
    const MAX_FREE: usize = 20;
    const MAX_WORK: u64 = 2_000_000_000;
    let words = nvars / 64 + 1;
    let bit = |set: &[u64], b: usize| set[b / 64] >> (b % 64) & 1 == 1;
    let mut in_system = vec![0u64; words];
    for x in xors {
        for &v in &x.vars {
            let b = (v - 1) as usize;
            in_system[b / 64] |= 1u64 << (b % 64);
        }
    }
    let mut lits = 0u64;
    for c in clauses {
        lits += c.len() as u64;
        for &l in c {
            let v = l.unsigned_abs() as usize;
            if v == 0 || v > nvars || !bit(&in_system, v - 1) {
                return None;
            }
        }
    }
    let mut pivot = vec![0u64; words];
    for &v in &red.pivot_var {
        let b = (v - 1) as usize;
        pivot[b / 64] |= 1u64 << (b % 64);
    }
    let free: Vec<usize> = (0..nvars).filter(|&b| bit(&in_system, b) && !bit(&pivot, b)).collect();
    if free.len() > MAX_FREE {
        return None;
    }
    let per_solution = red.pivot_var.len() as u64 * words as u64 + lits;
    if (1u64 << free.len()).saturating_mul(per_solution) > MAX_WORK {
        return None;
    }
    let mut chosen = vec![0u64; words];
    let mut model = vec![false; nvars];
    for s in 0..(1u64 << free.len()) {
        chosen.iter_mut().for_each(|w| *w = 0);
        for (j, &b) in free.iter().enumerate() {
            let on = s >> j & 1 == 1;
            model[b] = on;
            if on {
                chosen[b / 64] |= 1u64 << (b % 64);
            }
        }
        // a pivot is its row's right-hand side plus the free variables of the row
        for (i, &pv) in red.pivot_var.iter().enumerate() {
            let (row, rhs) = &red.rows[i];
            let odd = row.iter().zip(&chosen).map(|(a, b)| (a & b).count_ones()).sum::<u32>() & 1 == 1;
            model[(pv - 1) as usize] = *rhs ^ odd;
        }
        if model_satisfies(&model, clauses) {
            return Some(model);
        }
    }
    None
}

fn model_satisfies(model: &[bool], clauses: &[Vec<i32>]) -> bool {
    clauses.iter().all(|cl| {
        cl.iter().any(|&l| {
            let v = l.unsigned_abs() as usize;
            v >= 1 && v <= model.len() && model[v - 1] == (l > 0)
        })
    })
}

/// Unit-propagate the current partial assignment (`assign[v]`, 1-indexed)
/// through `clauses` to a fixpoint.  Returns `false` on conflict.
fn bcp(clauses: &[Vec<i32>], assign: &mut [Option<bool>]) -> bool {
    let mut changed = true;
    while changed {
        changed = false;
        for cl in clauses {
            let mut last_unassigned: i32 = 0;
            let mut n_unassigned = 0;
            let mut satisfied = false;
            for &l in cl {
                match assign[l.unsigned_abs() as usize] {
                    Some(b) => {
                        if b == (l > 0) {
                            satisfied = true;
                            break;
                        }
                    }
                    None => {
                        n_unassigned += 1;
                        last_unassigned = l;
                    }
                }
            }
            if satisfied {
                continue;
            }
            if n_unassigned == 0 {
                return false; // all literals false → conflict
            }
            if n_unassigned == 1 {
                let v = last_unassigned.unsigned_abs() as usize;
                let want = last_unassigned > 0;
                match assign[v] {
                    Some(b) if b != want => return false,
                    Some(_) => {}
                    None => {
                        assign[v] = Some(want);
                        changed = true;
                    }
                }
            }
        }
    }
    true
}

/// Run the full XOR-recovery + Gaussian-elimination pre-pass.
///
/// `mixed_nvars_cap`: skip the (dense, O(nvars²)-ish) elimination for MIXED
/// formulas above this many variables — on those the GE-forced-unit payoff
/// rarely justifies minutes of budget (a 487k-var instance was observed
/// burning 30+ minutes here).  PURE-XOR formulas are never gated: GE
/// outright decides them (e.g. tseitin_grid_n400, 319k vars, ~430s, +1
/// certified).
///
/// `simplify_mixed`: on a MIXED formula whose XOR system is consistent,
/// propagate the GE-forced units through the formula and return the
/// residual (`Simplified`).  A caller that cannot use the residual — in
/// certified mode the engine must refute the ORIGINAL formula — passes
/// `false` and gets `Indeterminate` straight after the elimination.  The
/// propagation is the expensive part: on the bitvector family a single
/// recovered unit clause cascaded through 3.4M clauses for 200 s, kissat
/// does the same propagation in under a second, and the result was then
/// discarded (1,974 s over the SC2022 anniversary set, 2026-10-09).
pub fn solve_xor_system(
    nvars: usize,
    clauses: &[Vec<i32>],
    mixed_work_cap: u64,
    simplify_mixed: bool,
) -> XorGaussResult {
    let (mut xors, consumed) = recover_xors(clauses);
    let n_consumed = consumed.iter().filter(|&&c| c).count();
    // The XORs on four variables that clauses on three of them imply join
    // a MIXED formula's system where it stays under the work cap below, so
    // that they never cost a system the elimination it had without them.
    // In a pure-XOR formula they are sums of its XORs and add nothing.
    if n_consumed != clauses.len() {
        let implied = implied_xors4(clauses);
        let rows = (xors.len() + implied.len()) as u64;
        if rows.saturating_mul((nvars / 64 + 1) as u64) <= mixed_work_cap {
            xors.extend(implied);
        }
    }
    if xors.is_empty() {
        return XorGaussResult::Indeterminate { recovered: 0, consumed: 0, total: clauses.len() };
    }
    // Mixed-formula GE only extracts forced units (a marginal payoff), and
    // its cost scales with the matrix size AND fill-in.  Gate it on a WORK
    // estimate — XOR rows × bitset width (nvars/64) — not on `nvars` alone:
    // dense crypto XOR systems slip under any reasonable nvars cap yet cost
    // minutes of useless elimination (e.g. Ascon-hash: ~79k arity-3 XORs
    // over 159k vars → ~2e8 work, 10+ min, returns nothing usable).  PURE-
    // XOR formulas are NEVER gated — there GE decides the instance
    // (tseitin_grid_n400: 160k XORs, ~580s, +1 certified).  `u64::MAX`
    // disables the gate.
    let words = (nvars / 64 + 1) as u64;
    let work = (xors.len() as u64).saturating_mul(words);
    if n_consumed != clauses.len() && work > mixed_work_cap {
        return XorGaussResult::Indeterminate {
            recovered: xors.len(),
            consumed: n_consumed,
            total: clauses.len(),
        };
    }
    let red = gauss(nvars, &xors);
    if red.unsat {
        return XorGaussResult::Unsat { by_bcp: false };
    }
    let indeterminate = || XorGaussResult::Indeterminate {
        recovered: xors.len(),
        consumed: n_consumed,
        total: clauses.len(),
    };

    // PURE-XOR formula → GE fully decides it (re-checked for safety).
    if n_consumed == clauses.len() {
        let model = red.pure_model(nvars);
        return if model_satisfies(&model, clauses) {
            XorGaussResult::Sat(model)
        } else {
            indeterminate()
        };
    }

    // MIXED formula whose XOR system leaves few solutions: try them.
    if let Some(model) = try_few_solutions(nvars, clauses, &xors, &red) {
        return XorGaussResult::Sat(model);
    }

    // MIXED formula: GE found variables forced to a constant (a global
    // linear consequence BCP can't see).  Propagate them through the
    // whole formula and eliminate the forced vars; search the residual.
    if !simplify_mixed {
        return indeterminate();
    }
    let units = red.forced_units();
    if units.is_empty() {
        return indeterminate();
    }
    let mut assign: Vec<Option<bool>> = vec![None; nvars + 1]; // 1-indexed
    for &(v, b) in &units {
        match assign[v as usize] {
            Some(old) if old != b => return XorGaussResult::Unsat { by_bcp: true },
            _ => assign[v as usize] = Some(b),
        }
    }
    if !bcp(clauses, &mut assign) {
        return XorGaussResult::Unsat { by_bcp: true };
    }

    // Build the residual: drop satisfied clauses, drop now-false literals.
    let mut residual: Vec<Vec<i32>> = Vec::new();
    for cl in clauses {
        let mut sat = false;
        let mut lits: Vec<i32> = Vec::new();
        for &l in cl {
            match assign[l.unsigned_abs() as usize] {
                Some(b) => {
                    if b == (l > 0) {
                        sat = true;
                        break;
                    }
                }
                None => lits.push(l),
            }
        }
        if sat {
            continue;
        }
        if lits.is_empty() {
            return XorGaussResult::Unsat { by_bcp: true }; // all literals false
        }
        residual.push(lits);
    }

    let forced: Vec<Option<bool>> = (1..=nvars).map(|v| assign[v]).collect();
    let forced_count = forced.iter().filter(|f| f.is_some()).count();

    if residual.is_empty() {
        // GE + BCP decided everything.
        let model: Vec<bool> = forced.iter().map(|f| f.unwrap_or(false)).collect();
        return if model_satisfies(&model, clauses) {
            XorGaussResult::Sat(model)
        } else {
            indeterminate()
        };
    }
    XorGaussResult::Simplified { clauses: residual, forced, recovered: xors.len(), forced_count }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// CNF for `a ⊕ b ⊕ c = 1`: the 4 clauses with even negation count.
    fn xor3_eq1() -> Vec<Vec<i32>> {
        vec![
            vec![1, 2, 3],     // 0 negs
            vec![1, -2, -3],   // 2 negs
            vec![-1, 2, -3],   // 2 negs
            vec![-1, -2, 3],   // 2 negs
        ]
    }

    #[test]
    fn recovers_an_xor_with_a_subsumed_clause_and_tries_the_solutions() {
        // a ^ b ^ c = 1 with (a | b | c) replaced by (a | b): still an XOR, and
        // the shorter clause is left over
        let mut cls = xor3_eq1();
        cls[0] = vec![1, 2];
        let (xors, consumed) = recover_xors(&cls);
        assert_eq!(xors.len(), 1);
        assert!(xors[0].rhs);
        assert_eq!(consumed, vec![false, true, true, true]);
        // one equation on three variables: four solutions, tried against every clause.
        // (a, b, c) = (0, 0, 1) satisfies the XOR and fails (a | b); a model must pass both.
        match solve_xor_system(3, &cls, u64::MAX, false) {
            XorGaussResult::Sat(m) => {
                assert!(m[0] ^ m[1] ^ m[2]);
                assert!(m[0] || m[1]);
            }
            other => panic!("expected SAT, got {:?}", other),
        }
        // with (-a) and (-b) as well no solution passes: nothing is claimed
        cls.push(vec![-1]);
        cls.push(vec![-2]);
        assert!(!matches!(solve_xor_system(3, &cls, u64::MAX, false), XorGaussResult::Sat(_)));
    }

    /// "Exactly two of the four literals" in its direct encoding: every
    /// three of them have a true one, and every three a false one.
    fn two_of_four(ls: [i32; 4]) -> Vec<Vec<i32>> {
        let mut cls = Vec::new();
        for out in 0..4 {
            let three: Vec<i32> = (0..4).filter(|&i| i != out).map(|i| ls[i]).collect();
            cls.push(three.clone());
            cls.push(three.iter().map(|l| -l).collect());
        }
        cls
    }

    /// The even-colouring formula of the complete graph on five vertices:
    /// one variable an edge, exactly two true edges at each vertex.  With
    /// `split`, edge 1 is two edges in a row, 1 and 11, joined at a vertex
    /// with exactly one true edge.  Every variable then lies at two
    /// vertices, so the five even sums and the one odd sum add up to 0 = 1.
    fn even_colouring_k5(split: bool) -> Vec<Vec<i32>> {
        let edges: Vec<(usize, usize)> = (0..5).flat_map(|u| (u + 1..5).map(move |v| (u, v))).collect();
        let mut cls = Vec::new();
        for v in 0..5 {
            let at: Vec<i32> = (0..10)
                .filter(|&e| edges[e].0 == v || edges[e].1 == v)
                .map(|e| if split && e == 0 && v == 1 { 11 } else { e as i32 + 1 })
                .collect();
            cls.extend(two_of_four([at[0], at[1], at[2], at[3]]));
        }
        if split {
            cls.extend([vec![1, 11], vec![-1, -11]]);
        }
        cls
    }

    #[test]
    fn recovers_the_xor_that_exactly_two_of_four_implies() {
        // no clause has all four variables, and no three variables carry an XOR
        let cls = two_of_four([1, 2, 3, 4]);
        assert!(recover_xors(&cls).0.is_empty());
        assert_eq!(implied_xors4(&cls), vec![XorConstraint { vars: vec![1, 2, 3, 4], rhs: false }]);
        // with one variable negated the sum of the four variables is odd
        assert_eq!(implied_xors4(&two_of_four([5, -7, 6, 9])), vec![XorConstraint { vars: vec![5, 6, 7, 9], rhs: true }]);
        // "at most two of four" excludes two of the eight odd assignments only
        let at_most: Vec<Vec<i32>> = cls.iter().filter(|c| c[0] < 0).cloned().collect();
        assert!(implied_xors4(&at_most).is_empty());
        // one clause less leaves an odd assignment that satisfies the rest
        for skip in 0..cls.len() {
            let rest: Vec<Vec<i32>> = (0..cls.len()).filter(|&i| i != skip).map(|i| cls[i].clone()).collect();
            assert!(implied_xors4(&rest).is_empty(), "without clause {skip}");
        }
        // both parities excluded: the two XORs contradict each other
        let mut both = cls.clone();
        both.extend(two_of_four([1, 2, 3, -4]));
        assert_eq!(implied_xors4(&both).len(), 2);
        assert!(matches!(solve_xor_system(4, &both, u64::MAX, false), XorGaussResult::Unsat { by_bcp: false }));
    }

    /// Every XOR that `implied_xors4` returns holds in every model of the
    /// clauses it read, and it returns the XOR of each set of four variables
    /// that the clauses on three of them force to one parity.  On six
    /// variables no run has more than four sets, so none is left out.
    #[test]
    fn implied_xors_agree_with_exhaustive_search() {
        // xorshift64*; three-literal clauses on six variables, most on four of them
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = |n: u64| {
            s ^= s >> 12;
            s ^= s << 25;
            s ^= s >> 27;
            (s.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 33) % n
        };
        let (mut found, mut formulas_with_one) = (0, 0);
        for _ in 0..3000 {
            let n = 4 + next(3) as u32;
            let m = 6 + next(22);
            let mut cls: Vec<Vec<i32>> = Vec::new();
            for _ in 0..m {
                let out = next(n as u64) as u32;
                let vs: Vec<u32> = (1..=n).filter(|&v| v != out + 1).take(3).collect();
                cls.push(vs.iter().map(|&v| if next(2) == 1 { -(v as i32) } else { v as i32 }).collect());
            }
            let xors = implied_xors4(&cls);
            // by search: for each set of four variables, the parities of the
            // assignments of the four that no clause inside the set excludes
            let mut expect: Vec<XorConstraint> = Vec::new();
            for mask in 0..1u32 << n {
                if mask.count_ones() != 4 {
                    continue;
                }
                let vars: Vec<u32> = (1..=n).filter(|v| mask >> (v - 1) & 1 == 1).collect();
                let inside: Vec<&Vec<i32>> = cls.iter().filter(|c| c.iter().all(|l| vars.contains(&l.unsigned_abs()))).collect();
                // only where each three of the four carry a clause
                let carried = (0..4).all(|o| inside.iter().any(|c| c.iter().all(|l| l.unsigned_abs() != vars[o])));
                if !carried {
                    continue;
                }
                let mut seen = [false; 2];
                for a in 0..16u32 {
                    let val = |l: &i32| (a >> vars.iter().position(|&v| v == l.unsigned_abs()).unwrap() & 1 == 1) == (*l > 0);
                    if inside.iter().all(|c| c.iter().any(val)) {
                        seen[(a.count_ones() & 1) as usize] = true;
                    }
                }
                for rhs in [false, true] {
                    // the XOR with this right-hand side holds if no assignment of the other parity is left
                    if !seen[!rhs as usize] {
                        expect.push(XorConstraint { vars: vars.clone(), rhs });
                    }
                }
            }
            let key = |x: &XorConstraint| (x.vars.clone(), x.rhs);
            let mut got = xors.clone();
            got.sort_by_key(key);
            expect.sort_by_key(key);
            assert_eq!(got, expect, "clauses {:?}", cls);
            found += got.len();
            formulas_with_one += !got.is_empty() as usize;
        }
        // the test is not vacuous: the random formulas do carry such XORs
        assert!(formulas_with_one >= 20 && found >= 20, "{formulas_with_one} formulas, {found} XORs");
    }

    #[test]
    fn even_colouring_is_refuted_by_the_implied_xors() {
        // unsatisfiable: six equations, each variable in two, and one odd sum
        let unsat = even_colouring_k5(true);
        assert_eq!(implied_xors4(&unsat).len(), 5);
        assert!(matches!(solve_xor_system(11, &unsat, u64::MAX, false), XorGaussResult::Unsat { by_bcp: false }));
        // under the work cap of one word a row: six rows of one word each
        assert!(matches!(solve_xor_system(11, &unsat, 6, false), XorGaussResult::Unsat { by_bcp: false }));
        // over it the implied XORs are left out, and the XOR on (1, 11) alone decides nothing
        assert!(matches!(solve_xor_system(11, &unsat, 5, false), XorGaussResult::Indeterminate { recovered: 1, .. }));
        // satisfiable: the five even sums leave 2^6 solutions, tried against every clause
        let sat = even_colouring_k5(false);
        match solve_xor_system(10, &sat, u64::MAX, false) {
            XorGaussResult::Sat(m) => assert!(model_satisfies(&m, &sat)),
            other => panic!("expected SAT, got {:?}", other),
        }
    }

    #[test]
    fn a_run_of_more_than_four_sets_is_left_out() {
        // (1, 2, 3) and (1, 2, 4) of "exactly two of four" share the
        // variables 1 and 2.  With clauses on (1, 2, 5) and (1, 2, 6) the
        // run has four sets and the XOR is still found; with one on
        // (1, 2, 7) too it has five and is left out.
        let mut cls = two_of_four([1, 2, 3, 4]);
        cls.extend([vec![1, 2, 5], vec![1, -2, 6]]);
        assert_eq!(implied_xors4(&cls).len(), 1);
        cls.push(vec![-1, 2, 7]);
        assert!(implied_xors4(&cls).is_empty());
        // "At most two of twelve" has a clause on every set of three, so
        // every set of four is a candidate.  The runs of at most four sets
        // hold those whose second smallest variable is 8 or more; none of
        // them carries an XOR.
        let mut all = Vec::new();
        for a in 1..=12 {
            for b in a + 1..=12 {
                for c in b + 1..=12 {
                    all.push(vec![-a, -b, -c]);
                }
            }
        }
        assert!(implied_xors4(&all).is_empty());
    }

    #[test]
    fn recovers_a_single_3xor() {
        let (xors, consumed) = recover_xors(&xor3_eq1());
        assert_eq!(xors.len(), 1);
        assert_eq!(xors[0].vars, vec![1, 2, 3]);
        assert!(xors[0].rhs, "a⊕b⊕c=1 → rhs true");
        assert!(consumed.iter().all(|&c| c), "all 4 clauses consumed");
    }

    /// The four clauses of the XOR of `vars` with right-hand side `rhs`:
    /// one for each assignment of the wrong parity, which it excludes.
    fn xor3(vars: [i32; 3], rhs: bool) -> Vec<Vec<i32>> {
        (0..8u32)
            .filter(|m| (m.count_ones() & 1 == 1) != rhs)
            .map(|m| (0..3).map(|j| if m >> j & 1 == 1 { -vars[j] } else { vars[j] }).collect())
            .collect()
    }

    /// The XORs come in the order of the first clause of each.  The groups
    /// are in a hash table, whose own order changes from run to run and from
    /// table to table.
    #[test]
    fn the_xors_come_in_the_order_of_their_first_clauses() {
        // 300 XORs on three variables each.  XOR i has the variables of block
        // (77 i) mod 300, so the order of the clauses is not the order of the
        // variables.  XOR i + 1 is written between the first clause of XOR i
        // and its other three, for every even i: the first clause decides.
        let block = |i: usize| {
            let b = ((i * 77) % 300) as i32 * 3;
            [b + 1, b + 2, b + 3]
        };
        let mut cls = Vec::new();
        for i in (0..300).step_by(2) {
            let (first, second) = (xor3(block(i), i % 3 == 0), xor3(block(i + 1), (i + 1) % 3 == 0));
            cls.push(first[0].clone());
            cls.extend(second);
            cls.extend(first[1..].iter().cloned());
        }
        let mut expected: Vec<XorConstraint> =
            (0..300).map(|i| XorConstraint { vars: block(i).iter().map(|&v| v as u32).collect(), rhs: i % 3 == 0 }).collect();
        // one more set of variables has the clauses of both XORs: the one
        // with the odd sum comes first, whichever clauses are written first
        cls.extend(xor3([901, 902, 903], false));
        cls.extend(xor3([901, 902, 903], true));
        expected.push(XorConstraint { vars: vec![901, 902, 903], rhs: true });
        expected.push(XorConstraint { vars: vec![901, 902, 903], rhs: false });
        let (xors, consumed) = recover_xors(&cls);
        assert_eq!(xors, expected);
        assert!(consumed.iter().all(|&c| c));
        // a second table has another order of its own: the list is the same
        assert_eq!(recover_xors(&cls).0, expected);
    }

    /// The reduced system is the same for every order of the XORs: `gauss`
    /// takes its rows in a scrambled order, which changes its work only.
    #[test]
    fn the_reduced_system_is_the_same_for_every_order_of_the_xors() {
        // xorshift64*; 20 to 58 random XORs on two to five of 40 variables
        let mut s = 0x2545_f491_4f6c_dd1du64;
        let mut next = |n: u64| {
            s ^= s >> 12;
            s ^= s << 25;
            s ^= s >> 27;
            (s.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 33) % n
        };
        // The pivot variables, whether 0 = 1 follows, and the pivot rows.  In
        // an inconsistent system a pivot row and the same row with the other
        // right-hand side both follow, so the rows are compared only in a
        // consistent one, where the stage reads them.
        let pivot_rows = |xs: &[XorConstraint]| {
            let red = gauss(40, xs);
            let rows = if red.unsat { Vec::new() } else { red.rows[..red.pivot_var.len()].to_vec() };
            (red.pivot_var.clone(), rows, red.unsat)
        };
        let (mut consistent, mut inconsistent) = (0, 0);
        for round in 0..20 {
            let mut xors: Vec<XorConstraint> = Vec::new();
            for _ in 0..20 + 2 * round {
                let mut vars: Vec<u32> = Vec::new();
                let k = 2 + next(4) as usize;
                while vars.len() < k {
                    let v = 1 + next(40) as u32;
                    if !vars.contains(&v) {
                        vars.push(v);
                    }
                }
                vars.sort_unstable();
                xors.push(XorConstraint { vars, rhs: next(2) == 1 });
            }
            let first = pivot_rows(&xors);
            if first.2 { inconsistent += 1 } else { consistent += 1 }
            let mut other = xors.clone();
            other.reverse();
            assert_eq!(pivot_rows(&other), first, "round {round}, reversed");
            other.rotate_left(7);
            assert_eq!(pivot_rows(&other), first, "round {round}, reversed and rotated");
        }
        assert!(consistent > 0 && inconsistent > 0, "{consistent} consistent, {inconsistent} inconsistent");
    }

    #[test]
    fn pure_xor_sat_model_checks_out() {
        // a⊕b⊕c=1 alone is satisfiable.
        match solve_xor_system(3, &xor3_eq1(), u64::MAX, true) {
            XorGaussResult::Sat(m) => assert!(model_satisfies(&m, &xor3_eq1())),
            other => panic!("expected Sat, got {other:?}"),
        }
    }

    #[test]
    fn contradictory_xors_are_unsat() {
        // a⊕b⊕c=1 AND a⊕b⊕c=0 over the same vars → UNSAT.  Supply all
        // 8 clauses (both parity buckets full).
        let mut cl = xor3_eq1();
        cl.extend(vec![
            vec![-1, -2, -3], // 3 negs (odd) → part of =0
            vec![-1, 2, 3],
            vec![1, -2, 3],
            vec![1, 2, -3],
        ]);
        assert!(matches!(solve_xor_system(3, &cl, u64::MAX, true),
                         XorGaussResult::Unsat { by_bcp: false }));
    }

    #[test]
    fn linear_system_unsat() {
        // x=1 (1-XOR), y=1 (1-XOR), and x⊕y=1 (2-XOR, CNF {(x∨y),(¬x∨¬y)}).
        // x=1,y=1 force x⊕y=0, contradicting x⊕y=1 → GE finds UNSAT.
        let cl = vec![vec![1], vec![2], vec![1, 2], vec![-1, -2]];
        assert!(matches!(solve_xor_system(2, &cl, u64::MAX, true),
                         XorGaussResult::Unsat { by_bcp: false }));
    }

    #[test]
    fn mixed_with_forced_unit_simplifies_and_reconstructs() {
        // x=1 (a 1-XOR ⇒ forced unit) + two non-XOR clauses.
        let orig = vec![vec![1], vec![-1, 2, 3], vec![2, -3, 4]];
        match solve_xor_system(4, &orig, u64::MAX, true) {
            XorGaussResult::Simplified { clauses, forced, .. } => {
                assert_eq!(forced[0], Some(true), "x forced true");
                // `x` must not appear in the residual any more.
                assert!(clauses.iter().all(|c| c.iter().all(|&l| l.unsigned_abs() != 1)));
                // Solve the residual (everything true works) and reconstruct.
                let mut model = vec![true; 4];
                for (i, f) in forced.iter().enumerate() {
                    if let Some(b) = f { model[i] = *b; }
                }
                assert!(model_satisfies(&model, &orig), "reconstructed model is valid");
            }
            other => panic!("expected Simplified, got {other:?}"),
        }
    }

    #[test]
    fn mixed_work_cap_skips_but_pure_xor_is_never_gated() {
        // The same mixed formula that Simplifies above: with a zero work
        // cap the (marginal) mixed GE is skipped → Indeterminate, not
        // Simplified.  This is the Ascon-class guard: a costly mixed GE that
        // would only extract forced units is short-circuited.
        let mixed = vec![vec![1], vec![-1, 2, 3], vec![2, -3, 4]];
        assert!(matches!(solve_xor_system(4, &mixed, 0, true),
                         XorGaussResult::Indeterminate { .. }));
        // PURE-XOR is NEVER gated (every clause consumed): even at cap 0 the
        // system is still decided — here a⊕b⊕c=1 is satisfiable.
        assert!(matches!(solve_xor_system(3, &xor3_eq1(), 0, true),
                         XorGaussResult::Sat(_)));
    }

    #[test]
    fn mixed_formula_is_indeterminate() {
        // One real XOR plus a stray non-XOR clause → not pure XOR.
        let mut cl = xor3_eq1();
        cl.push(vec![4, 5]); // length-2 over fresh vars, lone clause (not a full 2-XOR)
        assert!(matches!(
            solve_xor_system(5, &cl, u64::MAX, true),
            XorGaussResult::Indeterminate { .. }
        ));
    }

    #[test]
    fn without_simplification_a_consistent_mixed_system_stops_after_ge() {
        // The mixed formula that Simplifies above: with simplification off
        // (certified mode) the stage stops after the elimination.  The
        // refutations are unchanged: an inconsistent system is still UNSAT,
        // a pure-XOR formula still decided.
        let mixed = vec![vec![1], vec![-1, 2, 3], vec![2, -3, 4]];
        assert!(matches!(solve_xor_system(4, &mixed, u64::MAX, false),
                         XorGaussResult::Indeterminate { recovered: 1, .. }));
        let unsat = vec![vec![1], vec![2], vec![1, 2], vec![-1, -2]];
        assert!(matches!(solve_xor_system(2, &unsat, u64::MAX, false),
                         XorGaussResult::Unsat { by_bcp: false }));
        assert!(matches!(solve_xor_system(3, &xor3_eq1(), u64::MAX, false),
                         XorGaussResult::Sat(_)));
    }
}

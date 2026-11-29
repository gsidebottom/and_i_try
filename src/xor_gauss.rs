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
/// a per-clause flag marking whether it was consumed by some XOR.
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

    let mut xors = Vec::new();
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
                xors.push(XorConstraint {
                    vars: vars.clone(),
                    rhs: (1 ^ p) != 0,
                });
                for &ci in by_parity[p].values() {
                    consumed[ci] = true;
                }
            }
        }
    }
    (xors, consumed)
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

/// Gaussian-eliminate the XOR system over GF(2) (reduced row echelon).
fn gauss(nvars: usize, xors: &[XorConstraint]) -> Reduced {
    let words = nvars / 64 + 1;
    // Each row = (coefficient bitset over vars, rhs bit).  Bit v-1 ↔ var v.
    let mut rows: Vec<(Vec<u64>, bool)> = xors
        .iter()
        .map(|x| {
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
    let (xors, consumed) = recover_xors(clauses);
    let n_consumed = consumed.iter().filter(|&&c| c).count();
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

    #[test]
    fn recovers_a_single_3xor() {
        let (xors, consumed) = recover_xors(&xor3_eq1());
        assert_eq!(xors.len(), 1);
        assert_eq!(xors[0].vars, vec![1, 2, 3]);
        assert!(xors[0].rhs, "a⊕b⊕c=1 → rhs true");
        assert!(consumed.iter().all(|&c| c), "all 4 clauses consumed");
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

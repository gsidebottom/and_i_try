//! Certified parity UNSAT: VeriPB proofs for GF(2) Gaussian-elimination
//! refutations, after Gocht & Nordström, "Certifying Parity Reasoning
//! Efficiently Using Pseudo-Boolean Proofs" (AAAI'21 / JAIR).
//!
//! STANDALONE prover in the cook_pbp tradition: it re-derives everything it
//! needs from the raw CNF — strict XOR recovery (only complete canonical
//! 2^(k-1)-clause encodings, so every `rup` leaf in the emitted proof is
//! subsumed by, or propagation-refuted from, clauses that actually exist;
//! a unit clause is the XOR on one variable and is its own inequality),
//! then GF(2) elimination with provenance to find an inconsistent subset S
//! (every variable appears an even number of times across S, parities sum
//! odd), then the GN21 construction per XOR in S:
//!
//!   - a chain of 1-bit full adders introduced by reification (`red`),
//!     whose pol-derived equalities give  Σx = 2·Σcarries + y'
//!   - y' = b by brute force: 2^k `rup` leaves + a `pol` resolution tree
//!   - folds producing GEQ: Σx − 2·Σcarries ≥ b
//!     and LEQ: −Σx + 2·Σcarries ≥ −b
//!
//! and the closing step: the pol-sum of the GEQs has all-even variable
//! coefficients but an odd RHS, so divide-by-2 rounds up; multiply by 2 and
//! add the summed LEQs → 0 ≥ 1.  Polynomial in the clausal encoding size.
//!
//! Port of `tools/cook_parity_proof.py` (validated against VeriPB 3.0.2 on
//! x2_64/x2_72, tseitingrid6x185, tseitin_n188_d3, tseitin_grid_n250
//! (62.5k XORs), tseitin_d3_n100000 (100k XORs)).
//!
//! Since 2026-12-23 the recovery also takes the XORs on four variables that
//! clauses on three of them imply ([`crate::xor_gauss::implied_xors4`]); the
//! construction is the same, because each brute-force leaf of the wrong
//! parity still falsifies a clause of the formula.

#![allow(clippy::needless_range_loop, clippy::doc_lazy_continuation)]

use std::collections::HashMap;
use std::io::{self, Write};

// ─── Wide bitset (the Python big-int masks) ─────────────────────────────────

#[derive(Clone, Default)]
struct Bits(Vec<u64>);

impl Bits {
    fn set(&mut self, i: usize) {
        let w = i / 64;
        if self.0.len() <= w {
            self.0.resize(w + 1, 0);
        }
        self.0[w] |= 1u64 << (i % 64);
    }

    fn xor_assign(&mut self, other: &Bits) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        for (i, &w) in other.0.iter().enumerate() {
            self.0[i] ^= w;
        }
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn top_bit(&self) -> Option<usize> {
        let last = self.0.last()?;
        Some((self.0.len() - 1) * 64 + (63 - last.leading_zeros() as usize))
    }

    fn ones(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for (wi, &w) in self.0.iter().enumerate() {
            let mut w = w;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                out.push(wi * 64 + b);
                w &= w - 1;
            }
        }
        out
    }
}

// ─── Detection ──────────────────────────────────────────────────────────────

/// One recovered XOR constraint: `vars` (sorted, distinct) with parity `b`.
#[derive(Debug, Clone)]
pub struct Xor {
    pub vars: Vec<i32>,
    pub b: u8,
    /// For the XOR on one variable: the constraint id (clause number from 1)
    /// of the unit clause it was read from.  0 otherwise.
    pub unit: usize,
}

/// A parity refutation: the recovered XORs and the indices of an
/// inconsistent subset (sums to 0 = 1 over GF(2)).
#[derive(Debug)]
pub struct ParityRefutation {
    pub xors: Vec<Xor>,
    pub subset: Vec<usize>,
}

/// Strict XOR recovery: groups of clauses over the same variable set,
/// partitioned by EXCLUDED parity (so x^y=0 and x^y=1 over the same vars
/// both recover); a partition is an XOR iff it contains all 2^(k-1)
/// distinct wrong-parity assignments.
fn recover_xors(clauses: &[Vec<i32>]) -> Vec<Xor> {
    let mut groups: HashMap<Vec<i32>, Vec<usize>> = HashMap::new();
    // Unit clauses first: the XOR on one variable, x = 1 for (x) and x = 0
    // for (-x).  Elimination substitutes them into the other XORs.
    let mut xors = Vec::new();
    let mut seen_unit: std::collections::HashSet<i32> = Default::default();
    for (i, c) in clauses.iter().enumerate() {
        if c.len() == 1 && c[0] != 0 && seen_unit.insert(c[0]) {
            xors.push(Xor { vars: vec![c[0].abs()], b: (c[0] > 0) as u8, unit: i + 1 });
        }
    }
    for (i, c) in clauses.iter().enumerate() {
        if c.len() < 2 || c.len() > 24 {
            continue; // arity cap: 2^(k-1) clauses can't exist for huge k
        }
        let mut vs: Vec<i32> = c.iter().map(|l| l.abs()).collect();
        vs.sort_unstable();
        if vs.windows(2).any(|w| w[0] == w[1]) {
            continue; // duplicate var (tautology-ish) — not an XOR clause
        }
        groups.entry(vs).or_default().push(i);
    }
    // The clauses of two literals: a three-variable XOR is also recovered when
    // one of its four clauses is missing and one of these subsumes it.  The
    // `rup` leaf of that assignment is then refuted by the shorter clause.
    let pairs: std::collections::HashSet<(i32, i32)> =
        clauses.iter().filter(|c| c.len() == 2).map(|c| (c[0].min(c[1]), c[0].max(c[1]))).collect();
    // Each XOR of a group with the number of the group's first clause.
    let mut found: Vec<(usize, Xor)> = Vec::new();
    for (vs, ids) in groups {
        let k = vs.len();
        let need = 1usize << (k - 1);
        if ids.len() < need && !(k == 3 && ids.len() >= 3) {
            continue;
        }
        // Excluded assignment of a clause = each literal false; encode as a
        // bitmask over the sorted var positions; parity = #negative lits.
        let mut excl: [std::collections::HashSet<u32>; 2] =
            [Default::default(), Default::default()];
        for &ci in &ids {
            let c = &clauses[ci];
            let mut m: u32 = 0;
            let mut neg = 0usize;
            for &l in c {
                let pos = vs.binary_search(&l.abs()).unwrap();
                if l < 0 {
                    m |= 1 << pos;
                    neg += 1;
                }
            }
            excl[neg & 1].insert(m);
        }
        for par in 0..2usize {
            let mut complete = excl[par].len() == need;
            if !complete && k == 3 && excl[par].len() == 3 {
                for m in 0..8u32 {
                    if m.count_ones() as usize & 1 != par || excl[par].contains(&m) {
                        continue;
                    }
                    let lit = |i: usize| if m >> i & 1 == 1 { -vs[i] } else { vs[i] };
                    complete = [(0, 1), (0, 2), (1, 2)].iter().any(|&(i, j)| {
                        let (a, b) = (lit(i), lit(j));
                        pairs.contains(&(a.min(b), a.max(b)))
                    });
                }
            }
            if complete {
                found.push((ids[0], Xor { vars: vs.clone(), b: 1 - par as u8, unit: 0 }));
            }
        }
    }
    // The XORs in the order of the first clause of each, the order of the
    // Python original, whose dict keeps the order of insertion.  The table's
    // own order changes from run to run, and the refutation and the proof
    // would change with it.  Only the XORs are sorted, not the groups: a
    // formula can have millions of groups and a few XORs.  The sort keeps the
    // two XORs of one group in their order.
    found.sort_by_key(|x| x.0);
    xors.extend(found.into_iter().map(|x| x.1));
    // The XORs on four variables that clauses on three of them imply, as the
    // XOR stage recovers them.  The `rup` leaf of each assignment of the
    // wrong parity is refuted by the clause that excludes the assignment.
    for x in crate::xor_gauss::implied_xors4(clauses) {
        xors.push(Xor { vars: x.vars.iter().map(|&v| v as i32).collect(), b: x.rhs as u8, unit: 0 });
    }
    xors
}

/// GF(2) elimination with provenance.  Returns the indices of an
/// inconsistent subset, or `None` if the XOR system is consistent.
fn ge_unsat_subset(xors: &[Xor]) -> Option<Vec<usize>> {
    // The XORs on one variable (unit clauses) are substituted into the
    // others rather than stored as rows: a row is a bitset as wide as its
    // highest variable, and a formula can have very many units.
    let mut unit_of: HashMap<i32, usize> = HashMap::new();
    for (i, x) in xors.iter().enumerate() {
        if x.unit == 0 {
            continue;
        }
        match unit_of.get(&x.vars[0]) {
            Some(&j) if xors[j].b != x.b => return Some(vec![j, i]), // x = 0 and x = 1
            Some(_) => {}
            None => {
                unit_of.insert(x.vars[0], i);
            }
        }
    }
    let mut pivots: HashMap<usize, (Bits, u8, Bits)> = HashMap::new();
    for (i, x) in xors.iter().enumerate() {
        if x.unit != 0 {
            continue;
        }
        let mut mask = Bits::default();
        let mut b = x.b;
        let mut prov = Bits::default();
        prov.set(i);
        for &v in &x.vars {
            match unit_of.get(&v) {
                Some(&j) => {
                    b ^= xors[j].b;
                    prov.set(j);
                }
                None => mask.set(v as usize),
            }
        }
        loop {
            match mask.top_bit() {
                None => {
                    // Row reduced to 0 = b: inconsistent iff b == 1.
                    if b == 1 {
                        return Some(prov.ones());
                    }
                    break;
                }
                Some(piv) => {
                    if let Some((pm, pb, pp)) = pivots.get(&piv) {
                        let (pm, pb, pp) = (pm.clone(), *pb, pp.clone());
                        mask.xor_assign(&pm);
                        b ^= pb;
                        prov.xor_assign(&pp);
                    } else {
                        pivots.insert(piv, (mask, b, prov));
                        break;
                    }
                }
            }
        }
    }
    None
}

/// Detect a parity refutation in the CNF, or `None`.
pub fn detect_parity_refutation(clauses: &[Vec<i32>]) -> Option<ParityRefutation> {
    let xors = recover_xors(clauses);
    if xors.is_empty() {
        return None;
    }
    let subset = ge_unsat_subset(&xors)?;
    Some(ParityRefutation { xors, subset })
}

// ─── Emission ───────────────────────────────────────────────────────────────

struct Emit<'a, W: Write> {
    w: &'a mut W,
    id: usize,
}

impl<'a, W: Write> Emit<'a, W> {
    fn line(&mut self, s: &str) -> io::Result<()> {
        writeln!(self.w, "{}", s)
    }

    fn rule(&mut self, s: &str) -> io::Result<usize> {
        writeln!(self.w, "{}", s)?;
        self.id += 1;
        Ok(self.id)
    }
}

fn lit(v: usize, neg: bool) -> String {
    if neg { format!("~x{}", v) } else { format!("x{}", v) }
}

/// The two inequalities of the XOR on one variable, read from a unit clause
/// with constraint id `clause`: one of them is the clause, the other a
/// literal axiom.  Returns (geq_id, leq_id).
fn emit_unit<W: Write>(e: &mut Emit<W>, v: usize, b: u8, clause: usize) -> io::Result<(usize, usize)> {
    if b == 1 {
        // x >= 1 is the clause; -x >= -1 is ~x >= 0
        let leq = e.rule(&format!("pol {} ;", lit(v, true)))?;
        Ok((clause, leq))
    } else {
        // x >= 0 is an axiom; -x >= 0 is ~x >= 1, the clause
        let geq = e.rule(&format!("pol {} ;", lit(v, false)))?;
        Ok((geq, clause))
    }
}

/// Emit the GN21 machinery for one XOR.  Returns (geq_id, leq_id, next_var).
fn emit_xor<W: Write>(
    e: &mut Emit<W>,
    vs: &[i32],
    b: u8,
    mut next_var: usize,
) -> io::Result<(usize, usize, usize)> {
    let k = vs.len();
    // adder chain: running sum bit `chain`, carries ys, forced-zero pads ws
    let mut adders: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
    let mut ws: Vec<usize> = Vec::new();
    let mut chain = vs[0] as usize;
    let rest: Vec<usize> = vs[1..].iter().map(|&v| v as usize).collect();
    let mut i = 0;
    while i < rest.len() {
        let a = rest[i];
        let bb = if i + 1 < rest.len() {
            i += 2;
            rest[i - 1]
        } else {
            i += 1;
            let w = next_var;
            ws.push(w);
            next_var += 1;
            w
        };
        let y = next_var;
        let z = next_var + 1;
        next_var += 2;
        adders.push((chain, a, bb, y, z));
        chain = z;
    }
    let yp = chain; // y' = final sum bit
    // forced-zero pads
    let mut w_ids: HashMap<usize, usize> = HashMap::new();
    for &wv in &ws {
        let id = e.rule(&format!("red +1 {} >= 1 : x{} -> 0 ;", lit(wv, true), wv))?;
        w_ids.insert(wv, id);
    }
    // reifications + adder equalities
    let mut geq_ids = Vec::new();
    let mut leq_ids = Vec::new();
    for &(a, bb, c, y, z) in &adders {
        let r_ypos = e.rule(&format!(
            "red +2 {} +1 {} +1 {} +1 {} >= 2 : x{} -> 1 ;",
            lit(y, false), lit(a, true), lit(bb, true), lit(c, true), y))?;
        let r_yneg = e.rule(&format!(
            "red +2 {} +1 {} +1 {} +1 {} >= 2 : x{} -> 0 ;",
            lit(y, true), lit(a, false), lit(bb, false), lit(c, false), y))?;
        let r_zpos = e.rule(&format!(
            "red +3 {} +1 {} +1 {} +1 {} +2 {} >= 3 : x{} -> 1 ;",
            lit(z, false), lit(a, true), lit(bb, true), lit(c, true), lit(y, false), z))?;
        let r_zneg = e.rule(&format!(
            "red +3 {} +1 {} +1 {} +1 {} +2 {} >= 3 : x{} -> 0 ;",
            lit(z, true), lit(a, false), lit(bb, false), lit(c, false), lit(y, true), z))?;
        geq_ids.push(e.rule(&format!("pol {} {} 2 * + 3 d ;", r_zpos, r_ypos))?);
        leq_ids.push(e.rule(&format!("pol {} {} 2 * + 3 d ;", r_zneg, r_yneg))?);
    }
    // step 2: y'(b) >= 1 — 2^k rup leaves + resolution tree
    let ypb = lit(yp, b == 0);
    let mut cur: HashMap<u32, usize> = HashMap::new();
    for m in 0..(1u32 << k) {
        let mut terms = format!("+1 {}", ypb);
        for (j, &v) in vs.iter().enumerate() {
            let on = (m >> j) & 1 == 1;
            terms.push_str(&format!(" +1 {}", lit(v as usize, on)));
        }
        let id = e.rule(&format!("rup {} >= 1 ;", terms))?;
        cur.insert(m, id);
    }
    for j in (0..k).rev() {
        let mut nxt: HashMap<u32, usize> = HashMap::new();
        let keys: Vec<u32> = cur.keys().copied().collect();
        let mut sorted = keys;
        sorted.sort_unstable();
        for m in sorted {
            if (m >> j) & 1 == 1 {
                continue;
            }
            let a = cur[&m];
            let bb = cur[&(m | (1 << j))];
            let id = e.rule(&format!("pol {} {} + 2 d ;", a, bb))?;
            nxt.insert(m, id);
        }
        cur = nxt;
    }
    let ypb_id = cur[&0];
    // folds → GEQ / LEQ for the whole XOR
    let mut expr = leq_ids[0].to_string();
    for q in &leq_ids[1..] {
        expr.push_str(&format!(" {} +", q));
    }
    if b == 1 {
        expr.push_str(&format!(" {} +", ypb_id));
    } else {
        expr.push_str(&format!(" {} +", lit(yp, false)));
    }
    for &wv in &ws {
        expr.push_str(&format!(" {} +", w_ids[&wv]));
    }
    let geq = e.rule(&format!("pol {} ;", expr))?;
    let mut expr = geq_ids[0].to_string();
    for q in &geq_ids[1..] {
        expr.push_str(&format!(" {} +", q));
    }
    if b == 1 {
        expr.push_str(&format!(" {} +", lit(yp, true)));
    } else {
        expr.push_str(&format!(" {} +", ypb_id));
    }
    for &wv in &ws {
        expr.push_str(&format!(" {} +", lit(wv, false)));
    }
    let leq = e.rule(&format!("pol {} ;", expr))?;
    Ok((geq, leq, next_var))
}

/// Emit the full VeriPB proof for a parity refutation.
pub fn emit_parity_proof<W: Write>(
    pr: &ParityRefutation,
    n_clauses: usize,
    nvars: usize,
    w: &mut W,
) -> io::Result<()> {
    let mut e = Emit { w, id: n_clauses };
    e.line("pseudo-Boolean proof version 3.0")?;
    e.line(&format!(
        "% certified parity refutation (GN21): {} XOR(s) in the inconsistent subset",
        pr.subset.len()))?;
    e.line(&format!("f {};", n_clauses))?;
    let mut next_var = nvars + 1;
    let mut geqs = Vec::with_capacity(pr.subset.len());
    let mut leqs = Vec::with_capacity(pr.subset.len());
    for &i in &pr.subset {
        let x = &pr.xors[i];
        if x.unit != 0 {
            let (g, l) = emit_unit(&mut e, x.vars[0] as usize, x.b, x.unit)?;
            geqs.push(g);
            leqs.push(l);
            continue;
        }
        let (g, l, nv) = emit_xor(&mut e, &x.vars, x.b, next_var)?;
        geqs.push(g);
        leqs.push(l);
        next_var = nv;
    }
    // batched sums (avoid one giant pol line)
    fn batch_sum<W: Write>(e: &mut Emit<W>, ids: &[usize]) -> io::Result<usize> {
        let mut cur: Vec<usize> = ids.to_vec();
        while cur.len() > 1 {
            let mut nxt = Vec::new();
            for chunk in cur.chunks(512) {
                if chunk.len() == 1 {
                    nxt.push(chunk[0]);
                    continue;
                }
                let mut expr = chunk[0].to_string();
                for q in &chunk[1..] {
                    expr.push_str(&format!(" {} +", q));
                }
                nxt.push(e.rule(&format!("pol {} ;", expr))?);
            }
            cur = nxt;
        }
        Ok(cur[0])
    }
    let gsum = batch_sum(&mut e, &geqs)?;
    let lsum = batch_sum(&mut e, &leqs)?;
    e.rule(&format!("pol {} 2 d 2 * {} + ;", gsum, lsum))?;
    e.line("rup >= 1 ;")?;
    e.id += 1;
    e.line("")?;
    e.line("output NONE;")?;
    e.line("conclusion UNSAT : -1;")?;
    e.line("end pseudo-Boolean proof;")?;
    Ok(())
}

// ─── Tests ──────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detect_minimal_contradiction() {
        // x1^x2=1 and x1^x2=0 over the same var set.
        let cnf: Vec<Vec<i32>> = vec![
            vec![1, 2], vec![-1, -2],   // = 1
            vec![-1, 2], vec![1, -2],   // = 0
        ];
        let pr = detect_parity_refutation(&cnf).expect("refutation");
        assert_eq!(pr.xors.len(), 2);
        assert_eq!(pr.subset.len(), 2);
        let mut buf = Vec::new();
        emit_parity_proof(&pr, cnf.len(), 2, &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        assert!(s.starts_with("pseudo-Boolean proof version 3.0"));
        assert!(s.contains("red +1 ~x3 >= 1 : x3 -> 0 ;")); // pad for arity-2
        assert!(s.ends_with("end pseudo-Boolean proof;\n"));
    }

    #[test]
    fn unit_clauses_take_part() {
        // x1 ^ x2 ^ x3 = 0 with x1 = 1, x2 = 1, x3 = 1: inconsistent only with the units
        let cnf: Vec<Vec<i32>> = vec![
            vec![-1, 2, 3], vec![1, -2, 3], vec![1, 2, -3], vec![-1, -2, -3],
            vec![1], vec![2], vec![3],
        ];
        let pr = detect_parity_refutation(&cnf).expect("refutation");
        assert_eq!(pr.subset.len(), 4);
        let mut buf = Vec::new();
        emit_parity_proof(&pr, cnf.len(), 3, &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        // each unit gives the clause itself and one literal axiom
        assert_eq!(s.matches("pol ~x").count(), 3);
        assert!(s.contains("conclusion UNSAT"));
        // without the units the XOR alone is consistent
        assert!(detect_parity_refutation(&cnf[..4]).is_none());
    }

    #[test]
    fn an_xor_with_a_subsumed_clause_takes_part() {
        // x1 ^ x2 ^ x3 = 0 with (-1 | -2 | -3) replaced by (-1 | -2), and x1 ^ x2 ^ x3 = 1
        let cnf: Vec<Vec<i32>> = vec![
            vec![-1, 2, 3], vec![1, -2, 3], vec![1, 2, -3], vec![-1, -2],
            vec![1, 2, 3], vec![-1, -2, 3], vec![-1, 2, -3], vec![1, -2, -3],
        ];
        let pr = detect_parity_refutation(&cnf).expect("refutation");
        assert_eq!(pr.subset.len(), 2);
    }

    #[test]
    fn xors_implied_by_exactly_two_of_four_take_part() {
        // "exactly two of four" on (1, 2, 3, 4), an even sum, and on
        // (1, 2, 3, -4), an odd one: no clause has four variables
        let two_of_four = |ls: [i32; 4]| -> Vec<Vec<i32>> {
            (0..4)
                .flat_map(|out| {
                    let three: Vec<i32> = (0..4).filter(|&i| i != out).map(|i| ls[i]).collect();
                    [three.iter().map(|l| -l).collect(), three]
                })
                .collect()
        };
        let mut cnf = two_of_four([1, 2, 3, 4]);
        assert!(detect_parity_refutation(&cnf).is_none());
        cnf.extend(two_of_four([1, 2, 3, -4]));
        let pr = detect_parity_refutation(&cnf).expect("refutation");
        assert_eq!(pr.subset.len(), 2);
        let mut buf = Vec::new();
        emit_parity_proof(&pr, cnf.len(), 4, &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        // two XORs on four variables: 16 brute-force leaves each
        assert_eq!(s.lines().filter(|l| l.starts_with("rup +1 ")).count(), 32);
        assert!(s.contains("conclusion UNSAT"));
    }

    #[test]
    fn consistent_system_is_none() {
        // x1^x2=1, x2^x3=1 — consistent.
        let cnf: Vec<Vec<i32>> = vec![
            vec![1, 2], vec![-1, -2],
            vec![2, 3], vec![-2, -3],
        ];
        assert!(detect_parity_refutation(&cnf).is_none());
    }

    #[test]
    fn arity3_chain_contradiction() {
        // x1^x2^x3=0 (4 clauses) + x1^x2=1 + x3=... use x1^x2^x3=0 and
        // x1^x2^x3=1: direct contradiction at arity 3.
        let cnf: Vec<Vec<i32>> = vec![
            // = 0: exclude odd assignments
            vec![-1, 2, 3], vec![1, -2, 3], vec![1, 2, -3], vec![-1, -2, -3],
            // = 1: exclude even assignments
            vec![1, 2, 3], vec![-1, -2, 3], vec![-1, 2, -3], vec![1, -2, -3],
        ];
        let pr = detect_parity_refutation(&cnf).expect("refutation");
        assert_eq!(pr.subset.len(), 2);
        let mut buf = Vec::new();
        emit_parity_proof(&pr, cnf.len(), 3, &mut buf).unwrap();
        assert!(String::from_utf8(buf).unwrap().contains("conclusion UNSAT"));
    }

    /// The two clauses of x ^ y = b.
    fn xor2(x: i32, y: i32, b: u8) -> Vec<Vec<i32>> {
        if b == 1 { vec![vec![x, y], vec![-x, -y]] } else { vec![vec![-x, y], vec![x, -y]] }
    }

    /// The XORs are taken in the order of the first clause of each, so one
    /// formula has one refutation and one proof.  The groups are in a hash
    /// table, whose own order changes from run to run and from table to table.
    #[test]
    fn one_formula_gives_one_refutation_and_one_proof() {
        // The cycle x1 ^ x2 = 1, x2 ^ x3 = 0, ..., x40 ^ x1 = 0: an odd sum,
        // and no XOR can be left out.  Edge (7 i) mod 40 is written at place
        // i, so the order of the clauses is not the order of the variables.
        let edge = |i: usize| {
            let j = (i * 7) % 40;
            ((j + 1) as i32, ((j + 1) % 40 + 1) as i32, (j == 0) as u8)
        };
        let cnf: Vec<Vec<i32>> = (0..40).flat_map(|i| { let (x, y, b) = edge(i); xor2(x, y, b) }).collect();
        let proof = |cnf: &[Vec<i32>]| {
            let pr = detect_parity_refutation(cnf).expect("refutation");
            let mut buf = Vec::new();
            emit_parity_proof(&pr, cnf.len(), 40, &mut buf).unwrap();
            (pr, buf)
        };
        let (pr, bytes) = proof(&cnf);
        let written: Vec<(Vec<i32>, u8)> = (0..40).map(|i| { let (x, y, b) = edge(i); (vec![x.min(y), x.max(y)], b) }).collect();
        assert_eq!(pr.xors.iter().map(|x| (x.vars.clone(), x.b)).collect::<Vec<_>>(), written);
        assert_eq!(pr.subset, (0..40).collect::<Vec<_>>());
        // a second table has another order of its own: the proof is the same
        assert_eq!(proof(&cnf).1, bytes);

        // Two triangles with an odd sum each, on 1, 2, 3 and on 4, 5, 6.  The
        // XOR on 4 and 6 has the first clause of the formula and the last.
        // By first clauses the triangle on 4, 5, 6 is complete before the
        // one on 1, 2, 3, and it is the refutation; by last clauses, or by
        // variables, the other one would be.
        let far = xor2(4, 6, 1);
        let mut cnf = vec![far[0].clone()];
        for (x, y) in [(1, 2), (2, 3), (4, 5), (5, 6), (1, 3)] {
            cnf.extend(xor2(x, y, 1));
        }
        cnf.push(far[1].clone());
        let pr = detect_parity_refutation(&cnf).expect("refutation");
        let in_subset: Vec<Vec<i32>> = pr.subset.iter().map(|&i| pr.xors[i].vars.clone()).collect();
        assert_eq!(in_subset, vec![vec![4, 6], vec![4, 5], vec![5, 6]]);

        // Both XORs on one set of variables: the one with the odd sum comes
        // first, whichever clauses are written first.
        let mut cnf = xor2(1, 2, 0);
        cnf.extend(xor2(1, 2, 1));
        let pr = detect_parity_refutation(&cnf).expect("refutation");
        assert_eq!(pr.xors.iter().map(|x| x.b).collect::<Vec<_>>(), vec![1, 0]);
    }
}

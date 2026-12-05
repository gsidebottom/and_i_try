//! The `linmod` tactic: a system of linear equations modulo a prime p over
//! variables in one-hot encoding.
//!
//! Recognised encoding (the SAT Competition 2026 "linear-equations" family
//! of Harrison Green is the case p = 3, four variables per equation):
//!
//! * a variable x in {0, ..., p-1} is p Boolean variables under an
//!   at-least-one clause `(x_0 | ... | x_{p-1})`; at-most-one clauses may be
//!   present and are not needed;
//! * an equation `sum c_i x_i = b (mod p)` is one all-negative clause per
//!   violating tuple of values, `(-x_1^{a_1} | ... | -x_k^{a_k})`.
//!
//! The tactic reads the variables off the positive clauses and the
//! equations off the negative ones.  The negative clauses on one set of
//! variables (a scope) forbid some tuples of values; the tuples left must be
//! exactly the solutions of linear equations, an affine subspace, which is
//! decided by spanning their differences and counting.  One equation is the
//! usual case; two equations on the same variables, or a scope with no tuple
//! left (the equation `0 = 1`), are the others.  It then eliminates over
//! GF(p) and answers
//!
//! * SAT with a model, when the system is consistent, or
//! * UNSAT with a LINP certificate ([`super::linp`]), when it is not: the
//!   multipliers of the elimination that sum the equations to `0 = c`.
//!
//! Anything that does not fit is `NotApplicable`; no verdict is ever built
//! on a partial recognition.

use std::collections::{BTreeMap, HashMap};

use super::linp::{Certificate, Equation as CertEquation, FieldVar};

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub p: usize,
    pub vars: usize,
    pub equations: usize,
    pub rank: usize,
    /// Clauses on two values of one variable (true in every one-hot assignment).
    pub side_clauses: usize,
}

pub enum Linmod {
    NotApplicable(String),
    Sat { model: Vec<bool>, stats: Stats },
    Unsat { cert: Certificate, stats: Stats },
}

/// Largest p^k an equation's scope may have.
const MAX_TUPLES: usize = 1 << 16;

struct Eq {
    scope: Vec<u32>,
    coefs: Vec<u32>,
    rhs: u32,
    hints: Vec<u32>,
}

struct Row {
    co: BTreeMap<u32, u32>,
    rhs: u32,
    /// The row as a combination of the original equations.
    mult: BTreeMap<u32, u32>,
}

pub(super) fn is_prime(n: usize) -> bool {
    n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0)
}

/// dst -= f * src (mod p), dropping zero entries.
fn axpy(dst: &mut BTreeMap<u32, u32>, f: u32, src: &BTreeMap<u32, u32>, p: u32) {
    for (&k, &c) in src {
        let cur = dst.get(&k).copied().unwrap_or(0);
        let nv = (cur + p - (f * c) % p) % p;
        if nv == 0 {
            dst.remove(&k);
        } else {
            dst.insert(k, nv);
        }
    }
}

/// Run the tactic.  `p` is the length of the positive clauses, from the profile.
pub fn solve(nvars: usize, clauses: &[Vec<i32>], p: usize) -> Linmod {
    let na = |s: &str| Linmod::NotApplicable(s.to_string());
    if !(3..=251).contains(&p) || !is_prime(p) {
        return na("the group size is not a prime between 3 and 251");
    }
    const NONE: u32 = u32::MAX;
    let mut group_of = vec![NONE; nvars + 1];
    let mut value_of = vec![0u8; nvars + 1];
    let mut groups: Vec<Vec<i32>> = Vec::new();
    let mut alo: Vec<u32> = Vec::new();
    for (ci, c) in clauses.iter().enumerate() {
        if c.is_empty() {
            return na("an empty clause");
        }
        if c[0] < 0 {
            continue;
        }
        if c.iter().any(|&l| l < 0) {
            return na("a clause of mixed polarity");
        }
        if c.len() != p {
            return na("positive clauses of different lengths");
        }
        let g = groups.len() as u32;
        let mut lits = c.clone();
        lits.sort_unstable();
        for (a, &l) in lits.iter().enumerate() {
            let v = l as usize;
            if v > nvars || group_of[v] != NONE {
                return na("a Boolean variable in two groups");
            }
            group_of[v] = g;
            value_of[v] = a as u8;
        }
        groups.push(lits);
        alo.push(ci as u32 + 1);
    }
    // the negative clauses, by scope (the sorted set of variables they touch)
    let mut scopes: HashMap<Vec<u32>, HashMap<u32, u32>> = HashMap::new();
    let mut side = 0usize;
    let mut pairs: Vec<(u32, u8)> = Vec::new();
    for (ci, c) in clauses.iter().enumerate() {
        if c[0] > 0 {
            continue;
        }
        if c.iter().any(|&l| l > 0) {
            return na("a clause of mixed polarity");
        }
        pairs.clear();
        for &l in c {
            let v = l.unsigned_abs() as usize;
            if v > nvars || group_of[v] == NONE {
                return na("a Boolean variable outside every group");
            }
            pairs.push((group_of[v], value_of[v]));
        }
        pairs.sort_unstable();
        pairs.dedup();
        if pairs.windows(2).any(|w| w[0].0 == w[1].0) {
            side += 1;
            continue;
        }
        let k = pairs.len();
        if k < 2 {
            return na("a negative clause on a single variable");
        }
        let mut size = 1usize;
        for _ in 0..k {
            size = size.saturating_mul(p);
        }
        if size > MAX_TUPLES {
            return na("an equation's scope is too wide");
        }
        let scope: Vec<u32> = pairs.iter().map(|x| x.0).collect();
        let mut code = 0u32;
        for x in &pairs {
            code = code * p as u32 + x.1 as u32;
        }
        scopes.entry(scope).or_default().entry(code).or_insert(ci as u32 + 1);
    }
    if scopes.is_empty() {
        return na("no constraint between variables");
    }
    // each scope must be the solution set of linear equations (an affine subspace)
    let pm = p as u32;
    let inv = |a: u32| (1..pm).find(|&x| (a * x) % pm == 1).unwrap_or(1);
    let mut keys: Vec<&Vec<u32>> = scopes.keys().collect();
    keys.sort();
    let mut eqs: Vec<Eq> = Vec::with_capacity(keys.len());
    for scope in keys {
        let forb = &scopes[scope];
        let k = scope.len();
        let size = p.pow(k as u32);
        let weight = |i: usize| p.pow((k - 1 - i) as u32);
        let digits = |code: usize| -> Vec<u32> { (0..k).map(|i| ((code / weight(i)) % p) as u32).collect() };
        let allowed: Vec<usize> = (0..size).filter(|&c| !forb.contains_key(&(c as u32))).collect();
        // the scope's equations: (coefficients, right-hand side)
        let mut lin: Vec<(Vec<u32>, u32)> = Vec::new();
        if allowed.is_empty() {
            // every tuple is forbidden: the equation 0 = 1, which every tuple violates
            lin.push((vec![0; k], 1));
        } else {
            let a0 = digits(allowed[0]);
            // a reduced basis of the differences a - a0
            let mut basis: Vec<Vec<u32>> = Vec::new();
            let mut pivot: Vec<usize> = Vec::new();
            for &code in &allowed[1..] {
                if basis.len() == k {
                    break;
                }
                let mut d: Vec<u32> = digits(code).iter().zip(&a0).map(|(&x, &y)| (x + pm - y) % pm).collect();
                for (row, &pc) in basis.iter().zip(&pivot) {
                    let f = d[pc];
                    if f != 0 {
                        for j in 0..k {
                            d[j] = (d[j] + pm - (f * row[j]) % pm) % pm;
                        }
                    }
                }
                let Some(pc) = d.iter().position(|&x| x != 0) else { continue };
                let sc = inv(d[pc]);
                for x in d.iter_mut() {
                    *x = (*x * sc) % pm;
                }
                for row in basis.iter_mut() {
                    let f = row[pc];
                    if f != 0 {
                        for j in 0..k {
                            row[j] = (row[j] + pm - (f * d[j]) % pm) % pm;
                        }
                    }
                }
                basis.push(d);
                pivot.push(pc);
            }
            // the allowed tuples lie in a0 + span(basis), which has p^dim elements:
            // they are all of it exactly when there are that many
            if allowed.len() != p.pow(basis.len() as u32) {
                return na("a scope whose allowed tuples are not the solutions of linear equations");
            }
            // one equation per column without a pivot: the orthogonal complement of the span
            for f in (0..k).filter(|f| !pivot.contains(f)) {
                let mut c = vec![0u32; k];
                c[f] = 1;
                for (row, &pc) in basis.iter().zip(&pivot) {
                    c[pc] = (pm - row[f]) % pm;
                }
                let rhs = (0..k).map(|i| c[i] * a0[i]).sum::<u32>() % pm;
                lin.push((c, rhs));
            }
        }
        for (coefs, rhs) in lin {
            // a tuple that violates the equation is not allowed, so a clause forbids it
            let mut hints = Vec::new();
            for code in 0..size {
                let dg = digits(code);
                if (0..k).map(|i| coefs[i] * dg[i]).sum::<u32>() % pm != rhs {
                    match forb.get(&(code as u32)) {
                        Some(&ci) => hints.push(ci),
                        None => return na("internal: an allowed tuple violates its scope's equation"),
                    }
                }
            }
            eqs.push(Eq { scope: scope.clone(), coefs, rhs, hints });
        }
    }
    // Gaussian elimination over GF(p); every row remembers which equations it sums
    let mut pivots: BTreeMap<u32, Row> = BTreeMap::new();
    let mut contradiction: Option<BTreeMap<u32, u32>> = None;
    for (ei, e) in eqs.iter().enumerate() {
        let mut row = Row { co: BTreeMap::new(), rhs: e.rhs, mult: BTreeMap::from([(ei as u32, 1u32)]) };
        for (&g, &c) in e.scope.iter().zip(&e.coefs) {
            if c != 0 {
                row.co.insert(g, c);
            }
        }
        loop {
            let Some((&g, &f)) = row.co.iter().next() else { break };
            let Some(pr) = pivots.get(&g) else { break };
            axpy(&mut row.co, f, &pr.co, pm);
            row.rhs = (row.rhs + pm - (f * pr.rhs) % pm) % pm;
            axpy(&mut row.mult, f, &pr.mult, pm);
        }
        let Some((&g, &lead)) = row.co.iter().next() else {
            if row.rhs != 0 {
                contradiction = Some(row.mult);
                break;
            }
            continue;
        };
        let s = inv(lead);
        for c in row.co.values_mut() {
            *c = (*c * s) % pm;
        }
        row.rhs = (row.rhs * s) % pm;
        for m in row.mult.values_mut() {
            *m = (*m * s) % pm;
        }
        pivots.insert(g, row);
    }
    let stats = Stats { p, vars: groups.len(), equations: eqs.len(), rank: pivots.len(), side_clauses: side };
    if let Some(mult) = contradiction {
        let mut var_id: HashMap<u32, u32> = HashMap::new();
        let mut vars: Vec<FieldVar> = Vec::new();
        let mut ceqs: Vec<CertEquation> = Vec::new();
        for (&ei, &m) in &mult {
            if m == 0 {
                continue;
            }
            let e = &eqs[ei as usize];
            let mut terms = Vec::with_capacity(e.scope.len());
            for (&g, &c) in e.scope.iter().zip(&e.coefs) {
                let id = match var_id.get(&g) {
                    Some(&id) => id,
                    None => {
                        vars.push(FieldVar { alo: alo[g as usize], lits: groups[g as usize].clone() });
                        let id = vars.len() as u32 - 1;
                        var_id.insert(g, id);
                        id
                    }
                };
                terms.push((id, c));
            }
            ceqs.push(CertEquation { mult: m, rhs: e.rhs, terms, hints: e.hints.clone() });
        }
        let cert = Certificate { p: pm, vars, eqs: ceqs };
        // never claim UNSAT on a certificate our own checker rejects
        return match super::linp::check(clauses, &cert) {
            Ok(()) => Linmod::Unsat { cert, stats },
            Err(e) => Linmod::NotApplicable(format!("internal: the certificate did not check ({})", e)),
        };
    }
    // a solution: free variables 0, pivots from the last to the first
    let mut x = vec![0u32; groups.len()];
    for (&g, row) in pivots.iter().rev() {
        let mut s = row.rhs;
        for (&gg, &c) in row.co.iter() {
            if gg != g {
                s = (s + pm - (c * x[gg as usize]) % pm) % pm;
            }
        }
        x[g as usize] = s;
    }
    let mut model = vec![false; nvars];
    for (g, lits) in groups.iter().enumerate() {
        model[lits[x[g] as usize] as usize - 1] = true;
    }
    Linmod::Sat { model, stats }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hydra_star::{model_satisfies, profile::Profile};

    /// CNF of a system over GF(p): `n` one-hot variables (with at-most-one
    /// clauses) and one forbidden-tuple clause per violating tuple.
    fn encode(p: usize, n: usize, eqs: &[(Vec<usize>, Vec<usize>, usize)]) -> (usize, Vec<Vec<i32>>) {
        let var = |x: usize, a: usize| (x * p + a + 1) as i32;
        let mut cls = Vec::new();
        for x in 0..n {
            cls.push((0..p).map(|a| var(x, a)).collect());
            for a in 0..p {
                for b in a + 1..p {
                    cls.push(vec![-var(x, a), -var(x, b)]);
                }
            }
        }
        for (xs, cs, b) in eqs {
            let k = xs.len();
            for code in 0..p.pow(k as u32) {
                let digs: Vec<usize> = (0..k).map(|i| (code / p.pow((k - 1 - i) as u32)) % p).collect();
                if (0..k).map(|i| cs[i] * digs[i]).sum::<usize>() % p != *b {
                    cls.push((0..k).map(|i| -var(xs[i], digs[i])).collect());
                }
            }
        }
        (n * p, cls)
    }

    #[test]
    fn consistent_system_gets_a_model() {
        // x + y = 1, y + 2z = 0, x + z + w = 2 over GF(3)
        let (nv, cls) = encode(3, 4, &[(vec![0, 1], vec![1, 1], 1), (vec![1, 2], vec![1, 2], 0), (vec![0, 2, 3], vec![1, 1, 1], 2)]);
        let prof = Profile::scan(nv, &cls);
        assert_eq!(prof.linmod_possible(), Some(3));
        match solve(nv, &cls, 3) {
            Linmod::Sat { model, stats } => {
                assert!(model_satisfies(&model, &cls));
                assert_eq!((stats.vars, stats.equations, stats.rank), (4, 3, 3));
            }
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn inconsistent_system_gets_a_checked_certificate() {
        // x + y = 0 and y + z = 0 give x + 2z = 0 over GF(3); x + 2z = 1 contradicts
        let (nv, cls) = encode(3, 3, &[(vec![0, 1], vec![1, 1], 0), (vec![1, 2], vec![1, 1], 0), (vec![0, 2], vec![1, 2], 1)]);
        match solve(nv, &cls, 3) {
            Linmod::Unsat { cert, .. } => {
                assert_eq!(crate::hydra_star::linp::check(&cls, &cert), Ok(()));
                // the certificate survives its text form
                let mut text = Vec::new();
                cert.write(&mut text).unwrap();
                let back = Certificate::parse(std::str::from_utf8(&text).unwrap()).unwrap();
                assert_eq!(crate::hydra_star::linp::check(&cls, &back), Ok(()));
                // and does not check against a formula without one of its clauses
                let mut fewer = cls.clone();
                fewer.pop();
                assert!(crate::hydra_star::linp::check(&fewer, &back).is_err());
            }
            _ => panic!("expected UNSAT"),
        }
    }

    #[test]
    fn works_modulo_five_and_rejects_nonlinear_scopes() {
        let (nv, cls) = encode(5, 3, &[(vec![0, 1, 2], vec![1, 3, 4], 2), (vec![0, 1], vec![1, 1], 4)]);
        match solve(nv, &cls, 5) {
            Linmod::Sat { model, .. } => assert!(model_satisfies(&model, &cls)),
            _ => panic!("expected SAT"),
        }
        // forbid one more tuple: two tuples are left, not the solutions of linear equations
        let (nv, mut cls) = encode(3, 2, &[(vec![0, 1], vec![1, 1], 1)]);
        cls.push(vec![-1, -5]);
        assert!(matches!(solve(nv, &cls, 3), Linmod::NotApplicable(_)));
    }

    #[test]
    fn two_equations_on_the_same_variables() {
        // x + y = 1 and x + 2y = 0 over GF(3) share a scope: one tuple is left, (2, 2);
        // with y + z = 0 the solution is x = 2, y = 2, z = 1
        let (nv, cls) = encode(3, 3, &[(vec![0, 1], vec![1, 1], 1), (vec![0, 1], vec![1, 2], 0), (vec![1, 2], vec![1, 1], 0)]);
        match solve(nv, &cls, 3) {
            Linmod::Sat { model, stats } => {
                assert!(model_satisfies(&model, &cls));
                assert_eq!((stats.equations, stats.rank), (3, 3));
                assert!(model[2] && model[5] && model[7]);
            }
            _ => panic!("expected SAT"),
        }
        // x + y = 1 and x + y = 2 leave no tuple: the equation 0 = 1, certified
        let (nv, cls) = encode(3, 2, &[(vec![0, 1], vec![1, 1], 1), (vec![0, 1], vec![1, 1], 2)]);
        match solve(nv, &cls, 3) {
            Linmod::Unsat { cert, .. } => {
                assert_eq!(crate::hydra_star::linp::check(&cls, &cert), Ok(()));
                assert_eq!(cert.eqs.len(), 1);
            }
            _ => panic!("expected UNSAT"),
        }
        // a contradiction that needs both equations of the shared scope: they force
        // x = 2 and y = 2, y + z = 0 forces z = 1, and then x + z = 0, not 1
        let (nv, cls) = encode(3, 3, &[(vec![0, 1], vec![1, 1], 1), (vec![0, 1], vec![1, 2], 0),
                                       (vec![1, 2], vec![1, 1], 0), (vec![0, 2], vec![1, 1], 1)]);
        match solve(nv, &cls, 3) {
            Linmod::Unsat { cert, .. } => assert_eq!(crate::hydra_star::linp::check(&cls, &cert), Ok(())),
            _ => panic!("expected UNSAT"),
        }
    }
}

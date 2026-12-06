//! VeriPB proofs for the refutations of the `linmod` tactic.
//!
//! LINP ([`super::linp`]) is the tactic's own certificate.  This module
//! writes the same refutation as a VeriPB proof, a format the SAT
//! Competition accepts.  For a prime modulus the proof needs no at-most-one
//! clause of the field variables (step 3); for a composite one it needs all
//! of them in the formula.
//!
//! The construction is cutting planes with reification, after Gocht and
//! Nordstrom's parity proofs with p in place of 2.  For an equation
//! `sum c_i X_i = b (mod p)` let
//!
//! ```text
//! S = sum over terms i and values a of ((c_i a) mod p) [X_i = a]
//! ```
//!
//! an integer linear form in the formula's literals.
//!
//! 1. Fresh `h_t <-> S >= b + p t` for t = 1..T: the unary digits of
//!    `(S - b) / p`.
//! 2. Fresh `zG <-> S - p sum h_t >= b`, `zL <-> S - p sum h_t <= b` and
//!    `z <-> zG and zL`.
//! 3. The unit clause `z`, by cases over the tuples of values.  A tuple that
//!    violates the equation is forbidden by a clause of the formula.  For
//!    one that satisfies it, unit propagation fixes S, the `h_t`, `zG`, `zL`
//!    and `z`.  Every node of the case tree is a reverse-unit-propagation
//!    step on a clause.
//!
//!    S is fixed because unit propagation makes every other value of each
//!    term false.  Take a term with coefficient c and value a in the tuple,
//!    and another value a'.  If `c (a' - a)` is not 0 modulo p, the tuple
//!    with a' in place of a violates the equation.  The clause of the
//!    formula that forbids it then makes a' false, because the tuple's other
//!    values are true (or it is false, a conflict that ends the step too).
//!    For a prime p that holds for every term with c not 0, and a term with
//!    c = 0 has no literal in S.  For a composite p, `c (a' - a)` can be 0
//!    with a' not a, and the at-most-one clauses make a' false instead.
//! 4. From `z`: `S - p sum h_t = b`, as two inequalities.
//! 5. The multiplied equalities sum to `p (...) = B` with B not divisible by
//!    p.  Dividing the `>=` half by p rounds up; p times it plus the `<=`
//!    half is `0 >= 1`.
//!
//! The reference implementation is `tools/prototypes/linp2pbp.py`, which
//! requires the at-most-one clauses for every modulus; both were validated
//! against VeriPB 3.0.2.

use std::collections::HashSet;
use std::io::{self, Write};

use super::linp::{Certificate, Equation};

struct Emit<'a, W: Write> {
    w: &'a mut W,
    /// The id of the last constraint.
    id: usize,
    /// The last variable in use.
    fresh: usize,
}

impl<W: Write> Emit<'_, W> {
    fn line(&mut self, s: &str) -> io::Result<()> {
        writeln!(self.w, "{}", s)
    }
    fn rule(&mut self, s: &str) -> io::Result<usize> {
        writeln!(self.w, "{}", s)?;
        self.id += 1;
        Ok(self.id)
    }
    fn var(&mut self) -> usize {
        self.fresh += 1;
        self.fresh
    }
}

fn lit(l: i32) -> String {
    if l > 0 { format!("x{}", l) } else { format!("~x{}", -(l as i64)) }
}

fn pair(a: i32, b: i32) -> (i32, i32) {
    if a <= b { (a, b) } else { (b, a) }
}

/// `sum w l` as VeriPB terms.
fn lin(terms: &[(u64, String)]) -> String {
    terms.iter().map(|(w, l)| format!("+{} {}", w, l)).collect::<Vec<_>>().join(" ")
}

/// `sum w * (l >= 0)` as a `pol` expression of literal axioms.
fn axioms(terms: &[(u64, String)]) -> String {
    let mut s = String::new();
    for (i, (w, l)) in terms.iter().enumerate() {
        s.push_str(&format!("{} {} *", l, w));
        s.push_str(if i > 0 { " + " } else { " " });
    }
    s.trim_end().to_string()
}

/// Largest case tree [`emit`] writes for one equation.
const MAX_TUPLES: u64 = 1 << 20;

/// `Ok(())` when [`emit`] can write a proof for `cert`, a certificate that
/// [`super::linp::check`] accepts: the case trees are small, and for a
/// composite modulus every field variable is exactly-one by the formula's
/// clauses.  A prime modulus needs no at-most-one clause (step 3).
pub fn supported(clauses: &[Vec<i32>], cert: &Certificate) -> Result<(), String> {
    let p = cert.p as usize;
    if p < 2 {
        return Err("modulus below 2".into());
    }
    let prime = super::linmod::is_prime(p);
    let mut need: HashSet<(i32, i32)> = HashSet::new();
    for v in &cert.vars {
        if v.lits.len() != p || v.lits.iter().any(|&l| l == 0 || l == i32::MIN) {
            return Err("a field variable without p literals".into());
        }
        if v.alo == 0 {
            // a Boolean variable as the pair (not v, v) is exactly-one by itself
            if p != 2 || v.lits[0] != -v.lits[1] {
                return Err("a complementary pair is exactly-one only modulo 2".into());
            }
            continue;
        }
        if prime {
            continue; // step 3 needs no at-most-one clause
        }
        for i in 0..p {
            for j in i + 1..p {
                need.insert(pair(-v.lits[i], -v.lits[j]));
            }
        }
    }
    for c in clauses {
        if c.len() == 2 {
            need.remove(&pair(c[0], c[1]));
        }
    }
    if !need.is_empty() {
        return Err(format!("{} at-most-one clause(s) of the field variables are not in the formula", need.len()));
    }
    for e in &cert.eqs {
        let mut vs: Vec<u32> = e.terms.iter().map(|t| t.0).collect();
        vs.sort_unstable();
        if vs.windows(2).any(|w| w[0] == w[1]) || vs.last().is_some_and(|&v| v as usize >= cert.vars.len()) {
            return Err("an equation with a repeated or unknown variable".into());
        }
        let mut size = 1u64;
        for _ in 0..e.terms.len() {
            size = size.saturating_mul(p as u64);
        }
        if size > MAX_TUPLES {
            return Err("an equation with too many tuples for a case tree".into());
        }
    }
    Ok(())
}

/// The clause `(z or not prefix)`, children first; the root is the unit `z`,
/// or the empty clause when there is no `z`.  A full tuple that violates the
/// equation writes nothing: a clause of the formula forbids it.
fn tree<W: Write>(e: &mut Emit<W>, cert: &Certificate, eq: &Equation, z: Option<usize>,
                  sat: &dyn Fn(&[usize]) -> bool, prefix: &mut Vec<usize>) -> io::Result<usize> {
    if prefix.len() == eq.terms.len() {
        if !sat(prefix) {
            return Ok(0);
        }
    } else {
        for a in 0..cert.p as usize {
            prefix.push(a);
            tree(e, cert, eq, z, sat, prefix)?;
            prefix.pop();
        }
    }
    let mut s = String::from("rup");
    if let Some(z) = z {
        s.push_str(&format!(" +1 x{}", z));
    }
    for (t, &a) in prefix.iter().enumerate() {
        s.push_str(&format!(" +1 {}", lit(-cert.vars[eq.terms[t].0 as usize].lits[a])));
    }
    s.push_str(" >= 1 ;");
    e.rule(&s)
}

/// `sum m_i * (constraint i)` as one constraint, in batches.
fn weighted_sum<W: Write>(e: &mut Emit<W>, parts: &[(usize, u64)]) -> io::Result<usize> {
    let mut cur: Vec<(usize, u64)> = parts.to_vec();
    loop {
        let mut next = Vec::new();
        for chunk in cur.chunks(256) {
            let mut expr = String::new();
            for (i, (id, m)) in chunk.iter().enumerate() {
                expr.push_str(&format!("{} {} *", id, m));
                expr.push_str(if i > 0 { " + " } else { " " });
            }
            next.push((e.rule(&format!("pol {};", expr))?, 1));
        }
        if next.len() == 1 {
            return Ok(next[0].0);
        }
        cur = next;
    }
}

/// Write the VeriPB proof of `cert`.  Call [`supported`] first; the proof of
/// an unsupported certificate is written and does not verify.
pub fn emit<W: Write>(nvars: usize, nclauses: usize, cert: &Certificate, w: &mut W) -> io::Result<()> {
    let p = cert.p as u64;
    let mut e = Emit { w, id: nclauses, fresh: nvars };
    e.line("pseudo-Boolean proof version 3.0")?;
    e.line(&format!("% inconsistent linear system modulo {}: {} equation(s) sum to 0 = c with c not 0", p, cert.eqs.len()))?;
    e.line(&format!("f {};", nclauses))?;
    let mut geqs: Vec<(usize, u64)> = Vec::new();
    let mut leqs: Vec<(usize, u64)> = Vec::new();
    let mut closed = false;
    for eq in &cert.eqs {
        let (m, b) = (eq.mult as u64 % p, eq.rhs as u64 % p);
        if m == 0 {
            continue;
        }
        let wt: Vec<Vec<u64>> = eq.terms.iter().map(|&(_, c)| (0..p).map(|a| (c as u64 % p) * a % p).collect()).collect();
        let mut pos: Vec<(u64, String)> = Vec::new();
        let mut neg: Vec<(u64, String)> = Vec::new();
        for (t, &(x, _)) in eq.terms.iter().enumerate() {
            for a in 0..p as usize {
                if wt[t][a] > 0 {
                    let l = cert.vars[x as usize].lits[a];
                    pos.push((wt[t][a], lit(l)));
                    neg.push((wt[t][a], lit(-l)));
                }
            }
        }
        let total: u64 = pos.iter().map(|x| x.0).sum();
        let smax: u64 = wt.iter().map(|r| r.iter().copied().max().unwrap_or(0)).sum();
        let sat = |tuple: &[usize]| tuple.iter().enumerate().map(|(t, &a)| wt[t][a]).sum::<u64>() % p == b;
        if smax < b || (total == 0 && b != 0) {
            // no tuple satisfies the equation: the case tree ends in the empty clause
            tree(&mut e, cert, eq, None, &sat, &mut Vec::new())?;
            closed = true;
            break;
        }
        if total == 0 {
            continue; // 0 = 0
        }
        // 1. the unary digits of (S - b) / p
        let digits = (smax - b) / p;
        let hs: Vec<usize> = (0..digits).map(|_| e.var()).collect();
        for (t, &h) in hs.iter().enumerate() {
            let th = b + p * (t as u64 + 1);
            e.rule(&format!("red +{} ~x{} {} >= {} : x{} -> 0 ;", th, h, lin(&pos), th, h))?;
            e.rule(&format!("red +{} x{} {} >= {} : x{} -> 1 ;", total - th + 1, h, lin(&neg), total - th + 1, h))?;
        }
        // S + p sum (not h) is S - p sum h shifted by p * digits; W - S + p sum h is its mirror
        let mut up = pos.clone();
        let mut dn = neg.clone();
        for &h in &hs {
            up.push((p, format!("~x{}", h)));
            dn.push((p, format!("x{}", h)));
        }
        let (g, lr) = (b + p * digits, total - b);
        // 2. zG, zL and z
        let z = e.var();
        let mut zg: Option<(usize, usize, usize)> = None; // (variable, zG -> GEQ, z -> zG)
        let mut zl: Option<(usize, usize, usize)> = None;
        if g > 0 {
            let v = e.var();
            let fwd = e.rule(&format!("red +{} ~x{} {} >= {} : x{} -> 0 ;", g, v, lin(&up), g, v))?;
            e.rule(&format!("red +{} x{} {} >= {} : x{} -> 1 ;", total - b + 1, v, lin(&dn), total - b + 1, v))?;
            zg = Some((v, fwd, 0));
        }
        if lr > 0 {
            let v = e.var();
            let fwd = e.rule(&format!("red +{} ~x{} {} >= {} : x{} -> 0 ;", lr, v, lin(&dn), lr, v))?;
            e.rule(&format!("red +{} x{} {} >= {} : x{} -> 1 ;", g + 1, v, lin(&up), g + 1, v))?;
            zl = Some((v, fwd, 0));
        }
        let mut back = format!("red +1 x{}", z);
        for q in [&mut zg, &mut zl].into_iter().flatten() {
            q.2 = e.rule(&format!("red +1 ~x{} +1 x{} >= 1 : x{} -> 0 ;", z, q.0, z))?;
            back.push_str(&format!(" +1 ~x{}", q.0));
        }
        e.rule(&format!("{} >= 1 : x{} -> 1 ;", back, z))?;
        // 3. the unit z
        let zid = tree(&mut e, cert, eq, Some(z), &sat, &mut Vec::new())?;
        // 4. the two halves of S - p sum h = b
        let geq = match zg {
            Some((_, fwd, imp)) => {
                let u = e.rule(&format!("pol {} {} + ;", imp, zid))?;
                e.rule(&format!("pol {} {} {} * + ;", fwd, u, g))?
            }
            None => e.rule(&format!("pol {} ;", axioms(&up)))?,
        };
        let leq = match zl {
            Some((_, fwd, imp)) => {
                let u = e.rule(&format!("pol {} {} + ;", imp, zid))?;
                e.rule(&format!("pol {} {} {} * + ;", fwd, u, lr))?
            }
            None => e.rule(&format!("pol {} ;", axioms(&dn)))?,
        };
        geqs.push((geq, m));
        leqs.push((leq, m));
    }
    if !closed {
        // 5. the sum has coefficients divisible by p and a right-hand side that is not
        let gs = weighted_sum(&mut e, &geqs)?;
        let ls = weighted_sum(&mut e, &leqs)?;
        e.rule(&format!("pol {} {} d {} * {} + ;", gs, p, p, ls))?;
        e.rule("rup >= 1 ;")?;
    }
    e.line("output NONE;")?;
    e.line("conclusion UNSAT : -1;")?;
    e.line("end pseudo-Boolean proof;")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hydra_star::linp::FieldVar;

    /// x + y = 0, x + 2y = 0 and x = 1 over GF(3), one-hot with at-most-one clauses.
    fn small() -> (Vec<Vec<i32>>, Certificate) {
        let var = |x: i32, a: i32| x * 3 + a + 1;
        let mut cls: Vec<Vec<i32>> = Vec::new();
        for x in 0..2 {
            cls.push((0..3).map(|a| var(x, a)).collect());
            for a in 0..3 {
                for b in a + 1..3 {
                    cls.push(vec![-var(x, a), -var(x, b)]);
                }
            }
        }
        // forbidden tuples, with the hints in lexicographic order
        let mut eq = |cs: [u32; 2], rhs: u32, mult: u32| -> Equation {
            let mut hints = Vec::new();
            for a in 0..3u32 {
                for b in 0..3u32 {
                    if (cs[0] * a + cs[1] * b) % 3 != rhs {
                        cls.push(vec![-var(0, a as i32), -var(1, b as i32)]);
                        hints.push(cls.len() as u32);
                    }
                }
            }
            Equation { mult, rhs, terms: vec![(0, cs[0]), (1, cs[1])], hints }
        };
        // the three sum to 3x + 3y = 1, that is 0 = 1
        let eqs = vec![eq([1, 1], 0, 1), eq([1, 2], 0, 1), eq([1, 0], 1, 1)];
        let vars = vec![FieldVar { alo: 1, lits: vec![1, 2, 3] }, FieldVar { alo: 5, lits: vec![4, 5, 6] }];
        (cls, Certificate { p: 3, vars, eqs })
    }

    #[test]
    fn writes_a_proof_for_a_checked_certificate() {
        let (cls, cert) = small();
        assert_eq!(crate::hydra_star::linp::check(&cls, &cert), Ok(()));
        assert_eq!(supported(&cls, &cert), Ok(()));
        let mut buf = Vec::new();
        emit(6, cls.len(), &cert, &mut buf).unwrap();
        let s = String::from_utf8(buf).unwrap();
        assert!(s.starts_with("pseudo-Boolean proof version 3.0\n"));
        assert!(s.contains(&format!("f {};", cls.len())));
        assert!(s.contains(" 3 d 3 * "));
        assert!(s.ends_with("conclusion UNSAT : -1;\nend pseudo-Boolean proof;\n"));
        // fresh variables start after the formula's
        assert!(s.contains("x7") && !s.contains("x0 "));
    }

    /// Modulo a prime no at-most-one clause is needed; modulo a composite
    /// number all of them are.  `tests/star_2026_rules.rs` runs VeriPB on
    /// proofs for formulas without them.
    #[test]
    fn needs_the_at_most_one_clauses_only_for_a_composite_modulus() {
        let (cls, cert) = small();
        // without the six at-most-one clauses, two literals of one field variable each
        let one_var = |c: &Vec<i32>| c.len() == 2 && (c[0].abs() - 1) / 3 == (c[1].abs() - 1) / 3;
        let none: Vec<Vec<i32>> = cls.iter().filter(|c| !one_var(c)).cloned().collect();
        assert_eq!(cls.len() - none.len(), 6);
        assert_eq!(supported(&none, &cert), Ok(()));
        // modulo 4, two field variables with every at-most-one clause; supported
        // does not check the equations' hints, so there are none here
        let mut cls4: Vec<Vec<i32>> = vec![vec![1, 2, 3, 4], vec![5, 6, 7, 8]];
        for x in [0, 4] {
            for a in 1..=4 {
                for b in a + 1..=4 {
                    cls4.push(vec![-(x + a), -(x + b)]);
                }
            }
        }
        let vars = vec![FieldVar { alo: 1, lits: vec![1, 2, 3, 4] }, FieldVar { alo: 2, lits: vec![5, 6, 7, 8] }];
        let eqs = vec![Equation { mult: 1, rhs: 1, terms: vec![(0, 2), (1, 2)], hints: vec![] }];
        let cert4 = Certificate { p: 4, vars, eqs };
        assert_eq!(supported(&cls4, &cert4), Ok(()));
        cls4.pop();
        assert!(supported(&cls4, &cert4).is_err());
    }
}

//! LINP: a certificate that a CNF is unsatisfiable because it contains an
//! inconsistent system of linear equations modulo p.
//!
//! The certificate names three things and the checker verifies each against
//! the clauses, so nothing in it is trusted:
//!
//! 1. **Field variables.**  A field variable is a list of p literals of the
//!    CNF, literal `a` meaning "the variable has value a".  The checker needs
//!    only that at least one of them is true in every model: either a clause
//!    of the CNF all of whose literals are among them (the at-least-one
//!    clause of a one-hot encoding), or two of them are complementary (the
//!    Boolean encoding of a variable modulo 2: `-x x`).
//! 2. **Equations.**  `sum coef_i * var_i = rhs (mod p)`.  For every tuple of
//!    values that violates the equation, the certificate points at a clause
//!    of the CNF every literal of which is the negation of "var_i has value
//!    a_i" for some i: that clause is false whenever the variables take
//!    those values.
//! 3. **A refutation.**  A multiplier per equation such that the multiplied
//!    equations sum to `0 = c (mod p)` with c not 0: every variable's total
//!    coefficient is 0 modulo p and the total right-hand side is not.
//!
//! Soundness: from a model of the CNF read a value for each field variable
//! (a literal of it that is true); by (2) these values satisfy every
//! equation; by (3) no values do.  The modulus need not be prime.
//!
//! The same statement is proved in Lean for the checker `linp_check`:
//! `Linp.check_sound` in `proof/Linp/Sound.lean`.  [`check`] below is the
//! solver's own test of a certificate before it claims UNSAT; it makes the
//! same checks in the same order and is not the verified one.
//!
//! Text format (one item per line, clause indices 1-based in file order):
//!
//! ```text
//! linp 1 <p> <number of field variables> <number of equations>
//! v <alo clause index, or 0 for a complementary pair> <lit_0> ... <lit_{p-1}>
//! e <multiplier> <rhs> <k> <var_1> <coef_1> ... <var_k> <coef_k> <hint> ...
//! ```
//!
//! Field variables are numbered from 1 in the order of their `v` lines.  The
//! hints of an equation are one clause index per violating tuple, the tuples
//! `(a_1, ..., a_k)` in lexicographic order with `a_1` most significant.

use std::io::Write;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldVar {
    /// 1-based index of a clause whose literals are all among `lits`; 0 when
    /// `lits` contains a complementary pair instead.
    pub alo: u32,
    /// `lits[a]` is the literal that means "value a".
    pub lits: Vec<i32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    pub mult: u32,
    pub rhs: u32,
    /// (field variable, 0-based; coefficient)
    pub terms: Vec<(u32, u32)>,
    /// One 1-based clause index per violating tuple, lexicographic.
    pub hints: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    pub p: u32,
    pub vars: Vec<FieldVar>,
    pub eqs: Vec<Equation>,
}

impl Certificate {
    pub fn write<W: Write>(&self, w: &mut W) -> std::io::Result<()> {
        writeln!(w, "linp 1 {} {} {}", self.p, self.vars.len(), self.eqs.len())?;
        for v in &self.vars {
            write!(w, "v {}", v.alo)?;
            for l in &v.lits {
                write!(w, " {}", l)?;
            }
            writeln!(w)?;
        }
        for e in &self.eqs {
            write!(w, "e {} {} {}", e.mult, e.rhs, e.terms.len())?;
            for (v, c) in &e.terms {
                write!(w, " {} {}", v + 1, c)?;
            }
            for h in &e.hints {
                write!(w, " {}", h)?;
            }
            writeln!(w)?;
        }
        Ok(())
    }

    pub fn parse(text: &str) -> Result<Certificate, String> {
        let mut lines = text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('c'));
        let head: Vec<&str> = lines.next().ok_or("empty certificate")?.split_whitespace().collect();
        if head.len() != 5 || head[0] != "linp" || head[1] != "1" {
            return Err("expected the header `linp 1 <p> <vars> <equations>`".into());
        }
        let num = |s: &str| s.parse::<u32>().map_err(|_| format!("not a number: {:?}", s));
        let p = num(head[2])?;
        let (nv, ne) = (num(head[3])? as usize, num(head[4])? as usize);
        let mut vars = Vec::with_capacity(nv);
        let mut eqs = Vec::with_capacity(ne);
        for line in lines {
            let t: Vec<&str> = line.split_whitespace().collect();
            match t[0] {
                "v" => {
                    if t.len() < 2 {
                        return Err("short v line".into());
                    }
                    let alo = num(t[1])?;
                    let lits = t[2..].iter().map(|s| s.parse::<i32>().map_err(|_| format!("not a literal: {:?}", s)))
                        .collect::<Result<Vec<i32>, String>>()?;
                    vars.push(FieldVar { alo, lits });
                }
                "e" => {
                    if t.len() < 4 {
                        return Err("short e line".into());
                    }
                    let (mult, rhs, k) = (num(t[1])?, num(t[2])?, num(t[3])? as usize);
                    if t.len() < 4 + 2 * k {
                        return Err("e line shorter than its terms".into());
                    }
                    let mut terms = Vec::with_capacity(k);
                    for i in 0..k {
                        let v = num(t[4 + 2 * i])?;
                        if v == 0 {
                            return Err("field variables are numbered from 1".into());
                        }
                        terms.push((v - 1, num(t[5 + 2 * i])?));
                    }
                    let hints = t[4 + 2 * k..].iter().map(|s| num(s)).collect::<Result<Vec<u32>, String>>()?;
                    eqs.push(Equation { mult, rhs, terms, hints });
                }
                other => return Err(format!("unknown line kind {:?}", other)),
            }
        }
        if vars.len() != nv || eqs.len() != ne {
            return Err(format!("header announces {} variables and {} equations, found {} and {}", nv, ne, vars.len(), eqs.len()));
        }
        Ok(Certificate { p, vars, eqs })
    }
}

/// Check a certificate against the clauses (file order).  `Ok(())` means the
/// CNF is unsatisfiable.  The checks are the ones of the module comment and
/// of the Lean checker, in the same order.
pub fn check(clauses: &[Vec<i32>], cert: &Certificate) -> Result<(), String> {
    let p = cert.p as u64;
    if p < 2 {
        return Err("modulus below 2".into());
    }
    let clause = |idx: u32| -> Result<&Vec<i32>, String> {
        if idx == 0 || idx as usize > clauses.len() {
            Err(format!("clause index {} out of range", idx))
        } else {
            Ok(&clauses[idx as usize - 1])
        }
    };
    // 1. field variables
    for (i, v) in cert.vars.iter().enumerate() {
        if v.lits.len() as u64 != p {
            return Err(format!("field variable {} has {} literals, modulus is {}", i + 1, v.lits.len(), p));
        }
        if v.alo == 0 {
            // 0 is not a literal: `0` and `-0` are not a complementary pair
            let complementary = v.lits.iter().any(|&a| a != 0 && a != i32::MIN && v.lits.contains(&-a));
            if !complementary {
                return Err(format!("field variable {}: no at-least-one clause and no complementary pair", i + 1));
            }
        } else {
            let c = clause(v.alo)?;
            if !c.iter().all(|l| v.lits.contains(l)) {
                return Err(format!("field variable {}: clause {} has a literal outside the variable", i + 1, v.alo));
            }
        }
    }
    // 2. equations
    let mut acc = vec![0u64; cert.vars.len()];
    let mut rhs_sum = 0u64;
    for (ei, e) in cert.eqs.iter().enumerate() {
        let k = e.terms.len();
        for &(v, _) in &e.terms {
            if v as usize >= cert.vars.len() {
                return Err(format!("equation {}: field variable {} does not exist", ei + 1, v + 1));
            }
        }
        let mut hint = e.hints.iter();
        let mut tuple = vec![0u64; k];
        'tuples: loop {
            let lhs: u64 = e.terms.iter().zip(&tuple).map(|(&(_, c), &a)| (c as u64 % p) * a).sum::<u64>() % p;
            if lhs != e.rhs as u64 % p {
                let h = *hint.next().ok_or_else(|| format!("equation {}: too few hints", ei + 1))?;
                let c = clause(h)?;
                let forbidden = |l: i32| l != i32::MIN
                    && e.terms.iter().zip(&tuple).any(|(&(v, _), &a)| cert.vars[v as usize].lits[a as usize] == -l);
                if !c.iter().all(|&l| forbidden(l)) {
                    return Err(format!("equation {}: clause {} does not forbid the tuple {:?}", ei + 1, h, tuple));
                }
            }
            // next tuple, the last position least significant
            let mut i = k;
            loop {
                if i == 0 {
                    break 'tuples;
                }
                i -= 1;
                tuple[i] += 1;
                if tuple[i] < p {
                    break;
                }
                tuple[i] = 0;
            }
        }
        if hint.next().is_some() {
            return Err(format!("equation {}: more hints than violating tuples", ei + 1));
        }
        // 3. the linear combination
        let m = e.mult as u64 % p;
        for &(v, c) in &e.terms {
            acc[v as usize] = (acc[v as usize] + m * (c as u64 % p)) % p;
        }
        rhs_sum = (rhs_sum + m * (e.rhs as u64 % p)) % p;
    }
    if let Some(i) = acc.iter().position(|&a| a != 0) {
        return Err(format!("the combination leaves field variable {} with coefficient {}", i + 1, acc[i]));
    }
    if rhs_sum == 0 {
        return Err("the combination's right-hand side is 0: no contradiction".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// x = 1 and x = 0 over GF(2), Boolean encoding: clauses (1) and (-1).
    #[test]
    fn boolean_contradiction() {
        let cls = vec![vec![1], vec![-1]];
        // value 0 <-> literal -1, value 1 <-> literal 1
        let cert = Certificate {
            p: 2,
            vars: vec![FieldVar { alo: 0, lits: vec![-1, 1] }],
            eqs: vec![
                // x = 1: the violating value 0 is forbidden by clause 1 = (1) = -(lit of value 0)
                Equation { mult: 1, rhs: 1, terms: vec![(0, 1)], hints: vec![1] },
                // x = 0: the violating value 1 is forbidden by clause 2 = (-1)
                Equation { mult: 1, rhs: 0, terms: vec![(0, 1)], hints: vec![2] },
            ],
        };
        assert_eq!(check(&cls, &cert), Ok(()));
        let mut text = Vec::new();
        cert.write(&mut text).unwrap();
        let back = Certificate::parse(std::str::from_utf8(&text).unwrap()).unwrap();
        assert_eq!(back, cert);
        // a wrong hint is rejected
        let mut bad = cert.clone();
        bad.eqs[0].hints = vec![2];
        assert!(check(&cls, &bad).is_err());
        // multipliers that do not cancel are rejected
        let mut bad = cert.clone();
        bad.eqs[1].mult = 0;
        assert!(check(&cls, &bad).is_err());
    }

    /// A field variable must have a true literal in every model.  `0` is not
    /// a literal, so `0 0` is not a complementary pair; without that rule the
    /// satisfiable formula (1) would be "refuted" by the equation 0 = 1 over
    /// a variable with no meaning.
    #[test]
    fn zero_is_not_a_complementary_pair() {
        let cls = vec![vec![1]];
        let cert = Certificate {
            p: 2,
            vars: vec![FieldVar { alo: 0, lits: vec![0, 0] }],
            // x = 1: value 0 violates it and clause 1 = (1) would have to be -(lit of value 0) = -0
            eqs: vec![Equation { mult: 1, rhs: 1, terms: vec![(0, 0)], hints: vec![1, 1] }],
        };
        assert!(check(&cls, &cert).is_err());
        // the at-least-one clause must lie inside the variable's literals
        let cert = Certificate { p: 2, vars: vec![FieldVar { alo: 1, lits: vec![2, 3] }], eqs: vec![] };
        assert!(check(&cls, &cert).is_err());
    }
}

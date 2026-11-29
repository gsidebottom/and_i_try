// Copyright (c) 2026 Greg Sidebottom. Released under Apache 2.0.
//
//! CNF formulas and what it means to be unsatisfiable: the specification
//! every checker of this directory is proved against, and the DIMACS reader.
//!
//! A checker's main function is verified to satisfy
//!
//!     ensures r ==> unsatisfiable(cnf_view(f@))
//!
//! and the words on the right are defined here.  They say what
//! `proof/SatCert/Cnf.lean` says, in Verus.
//!
//! `parse_cnf` is outside `verus!` and is trusted, as `parseCnf` is in the
//! Lean checkers: the theorem speaks about the formula it returns.  It can
//! err only on the safe side.  Every clause it returns is a clause of the
//! file, literal for literal, and a formula with fewer clauses is no easier
//! to refute.

use vstd::prelude::*;

verus! {

/// An assignment gives every variable, a positive number, a truth value.
pub type Assignment = spec_fn(nat) -> bool;

/// The truth value of a literal.  `0` is not a literal and is never true.
pub open spec fn lit_true(a: Assignment, l: int) -> bool {
    if l > 0 {
        a(l as nat)
    } else if l < 0 {
        !a((-l) as nat)
    } else {
        false
    }
}

/// A clause is true when one of its literals is.
pub open spec fn clause_true(a: Assignment, c: Seq<int>) -> bool {
    exists|i: int| 0 <= i < c.len() && #[trigger] lit_true(a, c[i])
}

/// `a` satisfies `f`: every clause of `f` is true under `a`.
pub open spec fn satisfies(a: Assignment, f: Seq<Seq<int>>) -> bool {
    forall|j: int| 0 <= j < f.len() ==> #[trigger] clause_true(a, f[j])
}

/// No assignment satisfies `f`.
pub open spec fn unsatisfiable(f: Seq<Seq<int>>) -> bool {
    forall|a: Assignment| !#[trigger] satisfies(a, f)
}

/// A clause as the checkers hold it.
pub open spec fn clause_view(c: Seq<i32>) -> Seq<int> {
    c.map_values(|l: i32| l as int)
}

/// A formula as the checkers hold it: its clauses in file order.
pub open spec fn cnf_view(f: Seq<Vec<i32>>) -> Seq<Seq<int>> {
    f.map_values(|c: Vec<i32>| clause_view(c@))
}

/// A literal and its negation are never both true.
pub proof fn lemma_neg_not_both(a: Assignment, l: int)
    ensures !(lit_true(a, l) && lit_true(a, -l)),
{
}

/// One of a nonzero literal and its negation is true.
pub proof fn lemma_neg_one_true(a: Assignment, l: int)
    requires l != 0,
    ensures lit_true(a, l) || lit_true(a, -l),
{
}

/// A model makes clause `j` true: some literal of it is true.
pub proof fn lemma_model_clause(a: Assignment, f: Seq<Vec<i32>>, j: int) -> (k: int)
    requires
        satisfies(a, cnf_view(f)),
        0 <= j < f.len(),
    ensures
        0 <= k < f[j]@.len(),
        lit_true(a, f[j]@[k] as int),
{
    assert(clause_true(a, cnf_view(f)[j]));
    let k = choose|k: int| 0 <= k < cnf_view(f)[j].len() && #[trigger] lit_true(a, cnf_view(f)[j][k]);
    k
}

/// A clause of `f` all of whose literals are false contradicts a model.
pub proof fn lemma_false_clause(a: Assignment, f: Seq<Vec<i32>>, j: int)
    requires
        satisfies(a, cnf_view(f)),
        0 <= j < f.len(),
        forall|k: int| 0 <= k < f[j]@.len() ==> !lit_true(a, #[trigger] f[j]@[k] as int),
    ensures
        false,
{
    let k = lemma_model_clause(a, f, j);
}

} // verus!

/// The words of a line: maximal runs of characters other than blanks and tabs.
pub fn words(line: &str) -> impl Iterator<Item = &str> {
    line.split(|c| c == ' ' || c == '\t').filter(|w| !w.is_empty())
}

/// A decimal integer: an optional `-` and one or more digits.
pub fn parse_int(w: &str) -> Option<i64> {
    let digits = w.strip_prefix('-').unwrap_or(w);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    w.parse::<i64>().ok()
}

/// A decimal natural number: one or more digits.
pub fn parse_nat(w: &str) -> Option<u64> {
    if w.is_empty() || !w.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    w.parse::<u64>().ok()
}

/// The clauses of a DIMACS file in file order: the integers up to each `0`.
/// Comment lines (`c`) and the problem line (`p`) are skipped.  A line
/// starting with `%` ends the formula: the SATLIB end marker is `%` followed
/// by a line `0`, which is not an empty clause.  A last clause without its
/// `0` is an error, and so is a literal outside the range of `i32`.
pub fn parse_cnf(text: &str) -> Result<Vec<Vec<i32>>, String> {
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut cur: Vec<i32> = Vec::new();
    for line in text.split('\n') {
        let line = line.trim_matches(|c: char| c.is_ascii_whitespace());
        if line.starts_with('%') {
            break;
        }
        if line.is_empty() || line.starts_with('c') || line.starts_with('p') {
            continue;
        }
        let mut xs: Vec<i32> = Vec::new();
        for w in words(line) {
            match parse_int(w).and_then(|x| i32::try_from(x).ok()) {
                Some(x) => xs.push(x),
                None => return Err(format!("not a clause line: {line}")),
            }
        }
        for x in xs {
            if x == 0 {
                clauses.push(std::mem::take(&mut cur));
            } else {
                cur.push(x);
            }
        }
    }
    if !cur.is_empty() {
        return Err("the last clause is not terminated by 0".to_string());
    }
    Ok(clauses)
}

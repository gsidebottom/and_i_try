// Copyright (c) 2026 Greg Sidebottom. Released under Apache 2.0.
//
//! `linp_check_rs FORMULA.cnf CERTIFICATE`: the LINP checker in Rust,
//! verified with Verus.
//!
//! It accepts the certificates `proof/LinpCheck.lean` accepts, and its
//! checker `check` is verified to satisfy
//!
//!     ensures r ==> unsatisfiable(cnf_view(f@))
//!
//! with the formula semantics of `cnf.rs`.  Prints `s VERIFIED UNSAT` and
//! exits 0 when the certificate checks, prints `s NOT VERIFIED` and exits 1
//! when it does not, and exits 2 on a file it cannot read.
//!
//! A LINP certificate names
//!
//! 1. field variables: lists of `p` literals of the formula, literal `a`
//!    meaning "the variable has value `a`", one of which is true in every
//!    model: by a clause of the formula all of whose literals are among
//!    them, or by two of them that are complementary;
//! 2. equations `sum coef_i * var_i = rhs (mod p)`, and for every tuple of
//!    values that violates an equation, in lexicographic order with the
//!    first term most significant, a clause of the formula every literal of
//!    which is the negation of "var_i has value t_i" for some `i`;
//! 3. a multiplier per equation such that the multiplied equations sum to
//!    `0 = c (mod p)` with `c` not `0`.
//!
//! Trusted: Verus, Z3, rustc, and `parse_cnf` in `cnf.rs`.  The certificate
//! reader below is not: the theorem holds for every certificate, so a
//! misread certificate can only fail to check.

mod cnf;

use cnf::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

/// A field variable: `lits[a]` is the literal that means "value `a`".  `alo`
/// is the 1-based index of a clause whose literals are all among `lits`, or
/// `0` when `lits` contains a complementary pair instead.
pub struct FieldVar {
    pub alo: usize,
    pub lits: Vec<i32>,
}

/// `coef * var`, `var` a 0-based field variable.
pub struct Term {
    pub var: usize,
    pub coef: u64,
}

/// `sum coef * var = rhs (mod p)` with its multiplier in the refutation and
/// one clause index, 1-based, per violating tuple of values.
pub struct Equation {
    pub mult: u64,
    pub rhs: u64,
    pub terms: Vec<Term>,
    pub hints: Vec<usize>,
}

pub struct Cert {
    pub p: u64,
    pub vars: Vec<FieldVar>,
    pub eqs: Vec<Equation>,
}

// ---------------------------------------------------------------------------
// Congruence modulo p

pub open spec fn cong(x: int, y: int, p: int) -> bool {
    (x - y) % p == 0
}

proof fn lemma_cong_intro(x: int, y: int, k: int, p: int)
    requires
        p > 0,
        x - y == k * p,
    ensures
        cong(x, y, p),
{
    lemma_mod_multiples_basic(k, p);
}

proof fn lemma_cong_elim(x: int, y: int, p: int) -> (k: int)
    requires
        p > 0,
        cong(x, y, p),
    ensures
        x - y == k * p,
{
    lemma_fundamental_div_mod(x - y, p);
    lemma_mul_is_commutative(p, (x - y) / p);
    (x - y) / p
}

proof fn lemma_cong_refl(x: int, p: int)
    requires
        p > 0,
    ensures
        cong(x, x, p),
{
    lemma_cong_intro(x, x, 0, p);
}

proof fn lemma_cong_sym(x: int, y: int, p: int)
    requires
        p > 0,
        cong(x, y, p),
    ensures
        cong(y, x, p),
{
    let k = lemma_cong_elim(x, y, p);
    assert(y - x == (-k) * p) by (nonlinear_arith)
        requires
            x - y == k * p,
    ;
    lemma_cong_intro(y, x, -k, p);
}

proof fn lemma_cong_trans(x: int, y: int, z: int, p: int)
    requires
        p > 0,
        cong(x, y, p),
        cong(y, z, p),
    ensures
        cong(x, z, p),
{
    let k1 = lemma_cong_elim(x, y, p);
    let k2 = lemma_cong_elim(y, z, p);
    assert(x - z == (k1 + k2) * p) by (nonlinear_arith)
        requires
            x - y == k1 * p,
            y - z == k2 * p,
    ;
    lemma_cong_intro(x, z, k1 + k2, p);
}

proof fn lemma_cong_add(x1: int, y1: int, x2: int, y2: int, p: int)
    requires
        p > 0,
        cong(x1, y1, p),
        cong(x2, y2, p),
    ensures
        cong(x1 + x2, y1 + y2, p),
{
    let k1 = lemma_cong_elim(x1, y1, p);
    let k2 = lemma_cong_elim(x2, y2, p);
    assert((x1 + x2) - (y1 + y2) == (k1 + k2) * p) by (nonlinear_arith)
        requires
            x1 - y1 == k1 * p,
            x2 - y2 == k2 * p,
    ;
    lemma_cong_intro(x1 + x2, y1 + y2, k1 + k2, p);
}

proof fn lemma_cong_mul(x: int, y: int, z: int, p: int)
    requires
        p > 0,
        cong(x, y, p),
    ensures
        cong(z * x, z * y, p),
{
    let k = lemma_cong_elim(x, y, p);
    assert(z * x - z * y == (z * k) * p) by (nonlinear_arith)
        requires
            x - y == k * p,
    ;
    lemma_cong_intro(z * x, z * y, z * k, p);
}

/// `x mod p` is congruent to `x`.
proof fn lemma_cong_mod(x: int, p: int)
    requires
        p > 0,
    ensures
        cong(x % p, x, p),
{
    lemma_fundamental_div_mod(x, p);
    assert(x % p - x == (-(x / p)) * p) by (nonlinear_arith)
        requires
            x == p * (x / p) + x % p,
    ;
    lemma_cong_intro(x % p, x, -(x / p), p);
}

/// Equal remainders are congruent.
proof fn lemma_cong_of_mod_eq(x: int, y: int, p: int)
    requires
        p > 0,
        x % p == y % p,
    ensures
        cong(x, y, p),
{
    lemma_cong_mod(x, p);
    lemma_cong_mod(y, p);
    lemma_cong_sym(x % p, x, p);
    lemma_cong_trans(x, x % p, y, p);
}

/// A remainder congruent to `0` is `0`.
proof fn lemma_cong_small_zero(r: int, p: int)
    requires
        p > 0,
        0 <= r < p,
        cong(r, 0, p),
    ensures
        r == 0,
{
    lemma_small_mod(r as nat, p as nat);
}

// ---------------------------------------------------------------------------
// Field variables

/// Some literal of `lits` is true under `a`.
pub open spec fn has_true(a: Assignment, lits: Seq<i32>) -> bool {
    exists|i: int| 0 <= i < lits.len() && #[trigger] lit_true(a, lits[i] as int)
}

/// `x` is one of `lits`.
pub open spec fn in_lits(lits: Seq<i32>, x: int) -> bool {
    exists|m: int| 0 <= m < lits.len() && lits[m] as int == x
}

/// What the checker establishes of a field variable: it has `p` literals and
/// every model makes one of them true.
pub open spec fn var_ok(f: Seq<Vec<i32>>, p: nat, v: FieldVar) -> bool {
    &&& v.lits.len() == p
    &&& forall|a: Assignment| satisfies(a, cnf_view(f)) ==> #[trigger] has_true(a, v.lits@)
}

fn contains(lits: &Vec<i32>, x: i64) -> (r: bool)
    ensures
        r ==> in_lits(lits@, x as int),
{
    let mut i: usize = 0;
    while i < lits.len()
        invariant
            i <= lits.len(),
        decreases lits.len() - i,
    {
        if lits[i] as i64 == x {
            return true;
        }
        i += 1;
    }
    false
}

/// A field variable has `p` literals, and one of them is true in every
/// model: by a clause of the formula inside them, or by a complementary pair.
fn check_var(f: &Vec<Vec<i32>>, p: u64, v: &FieldVar) -> (r: bool)
    ensures
        r ==> var_ok(f@, p as nat, *v),
{
    if v.lits.len() as u64 != p {
        return false;
    }
    if v.alo == 0 {
        let mut i: usize = 0;
        while i < v.lits.len()
            invariant
                i <= v.lits.len(),
                v.lits.len() == p,
            decreases v.lits.len() - i,
        {
            let l = v.lits[i];
            if l != 0 && contains(&v.lits, -(l as i64)) {
                proof {
                    let m = choose|m: int| 0 <= m < v.lits@.len() && v.lits@[m] as int == -(l as int);
                    assert forall|a: Assignment| satisfies(a, cnf_view(f@)) implies #[trigger] has_true(a, v.lits@) by {
                        lemma_neg_one_true(a, l as int);
                        if lit_true(a, l as int) {
                            assert(lit_true(a, v.lits@[i as int] as int));
                        } else {
                            assert(lit_true(a, v.lits@[m] as int));
                        }
                    }
                }
                return true;
            }
            i += 1;
        }
        false
    } else {
        if v.alo > f.len() {
            return false;
        }
        let j = v.alo - 1;
        let c = &f[j];
        let mut k: usize = 0;
        while k < c.len()
            invariant
                k <= c.len(),
                j < f.len(),
                c@ == f@[j as int]@,
                v.lits.len() == p,
                forall|q: int| 0 <= q < k ==> #[trigger] in_lits(v.lits@, c@[q] as int),
            decreases c.len() - k,
        {
            if !contains(&v.lits, c[k] as i64) {
                return false;
            }
            k += 1;
        }
        proof {
            assert forall|a: Assignment| satisfies(a, cnf_view(f@)) implies #[trigger] has_true(a, v.lits@) by {
                let q = lemma_model_clause(a, f@, j as int);
                assert(in_lits(v.lits@, c@[q] as int));
                let m = choose|m: int| 0 <= m < v.lits@.len() && v.lits@[m] as int == c@[q] as int;
                assert(lit_true(a, v.lits@[m] as int));
            }
        }
        true
    }
}

// ---------------------------------------------------------------------------
// Equations and the tuples that violate them

/// `sum coef_i * t_i` over the first `n` terms.
pub open spec fn dot(terms: Seq<Term>, t: Seq<u64>, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        dot(terms, t, (n - 1) as nat) + (terms[n - 1].coef as int) * (t[n - 1] as int)
    }
}

/// The literal "the variable of term `i` has value `t_i`" exists.
pub open spec fn term_lit_defined(vars: Seq<FieldVar>, terms: Seq<Term>, t: Seq<u64>, i: int) -> bool {
    &&& 0 <= i < terms.len()
    &&& i < t.len()
    &&& (terms[i].var as int) < vars.len()
    &&& (t[i] as int) < vars[terms[i].var as int].lits.len()
}

/// The literal "the variable of term `i` has value `t_i`".
pub open spec fn term_lit(vars: Seq<FieldVar>, terms: Seq<Term>, t: Seq<u64>, i: int) -> int {
    vars[terms[i].var as int].lits@[t[i] as int] as int
}

/// `l` is the negation of "the variable of term i has value t_i" for some `i`.
pub open spec fn negates_some(vars: Seq<FieldVar>, terms: Seq<Term>, t: Seq<u64>, l: int) -> bool {
    exists|i: int| term_lit_defined(vars, terms, t, i) && #[trigger] term_lit(vars, terms, t, i) == -l
}

/// Every literal of `c` is false when the terms' variables take the values `t`.
pub open spec fn forbids(vars: Seq<FieldVar>, terms: Seq<Term>, t: Seq<u64>, c: Seq<i32>) -> bool {
    forall|k: int| 0 <= k < c.len() ==> #[trigger] negates_some(vars, terms, t, c[k] as int)
}

pub open spec fn tuple_in_range(t: Seq<u64>, p: nat, k: nat) -> bool {
    &&& t.len() == k
    &&& forall|i: int| 0 <= i < k ==> (#[trigger] t[i] as int) < p
}

pub open spec fn violates(terms: Seq<Term>, rhs: u64, t: Seq<u64>, p: nat) -> bool {
    dot(terms, t, terms.len()) % (p as int) != (rhs as int) % (p as int)
}

/// A clause of the formula forbids the tuple.
pub open spec fn justified(f: Seq<Vec<i32>>, vars: Seq<FieldVar>, terms: Seq<Term>, t: Seq<u64>) -> bool {
    exists|j: int| 0 <= j < f.len() && #[trigger] forbids(vars, terms, t, f[j]@)
}

pub open spec fn tuple_covered(
    f: Seq<Vec<i32>>,
    vars: Seq<FieldVar>,
    terms: Seq<Term>,
    rhs: u64,
    p: nat,
    t: Seq<u64>,
) -> bool {
    violates(terms, rhs, t, p) ==> justified(f, vars, terms, t)
}

/// What the checker establishes of an equation: its variables exist, and a
/// clause of the formula forbids every tuple of values that violates it.
pub open spec fn eq_ok(f: Seq<Vec<i32>>, vars: Seq<FieldVar>, p: nat, e: Equation) -> bool {
    &&& forall|i: int| 0 <= i < e.terms.len() ==> (#[trigger] e.terms@[i].var as int) < vars.len()
    &&& forall|t: Seq<u64>|
        tuple_in_range(t, p, e.terms.len() as nat) ==> #[trigger] tuple_covered(f, vars, e.terms@, e.rhs, p, t)
}

proof fn lemma_dot_step(d: int, c: int, t: int, p: int)
    requires
        p > 0,
    ensures
        (d + c * t) % p == ((d % p) + (c % p) * t) % p,
{
    lemma_add_mod_noop(d, c * t, p);
    lemma_mul_mod_noop_left(c, t, p);
    lemma_add_mod_noop(d % p, (c % p) * t, p);
    lemma_mod_twice(d, p);
}

/// `sum coef_i * t_i mod p`.
fn dot_mod(terms: &Vec<Term>, t: &Vec<u64>, p: u64) -> (r: u64)
    requires
        p >= 2,
        t.len() == terms.len(),
        forall|i: int| 0 <= i < t.len() ==> (#[trigger] t@[i]) < p,
    ensures
        r as int == dot(terms@, t@, terms.len() as nat) % (p as int),
{
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    proof {
        lemma_small_mod(0, p as nat);
    }
    while i < terms.len()
        invariant
            i <= terms.len(),
            t.len() == terms.len(),
            p >= 2,
            forall|q: int| 0 <= q < t.len() ==> (#[trigger] t@[q]) < p,
            acc < p,
            acc as int == dot(terms@, t@, i as nat) % (p as int),
        decreases terms.len() - i,
    {
        let c = terms[i].coef % p;
        let ti = t[i];
        assert((c as int) * (ti as int) <= (p as int - 1) * (p as int - 1)) by (nonlinear_arith)
            requires
                c < p,
                ti < p,
        ;
        assert((p as int - 1) * (p as int - 1) + (p as int) <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff) by (nonlinear_arith)
            requires
                p <= 0xffff_ffff_ffff_ffff,
        ;
        let prod: u128 = (c as u128) * (ti as u128);
        let s: u128 = ((acc as u128) + prod) % (p as u128);
        proof {
            lemma_dot_step(dot(terms@, t@, i as nat), terms@[i as int].coef as int, ti as int, p as int);
        }
        acc = s as u64;
        i += 1;
    }
    acc
}

fn negates_some_exec(vars: &Vec<FieldVar>, terms: &Vec<Term>, t: &Vec<u64>, l: i32) -> (r: bool)
    ensures
        r ==> negates_some(vars@, terms@, t@, l as int),
{
    let neg: i64 = -(l as i64);
    let mut i: usize = 0;
    while i < terms.len() && i < t.len()
        invariant
            i <= terms.len(),
            neg as int == -(l as int),
        decreases terms.len() - i,
    {
        let x = terms[i].var;
        if x < vars.len() {
            let a = t[i];
            if a < vars[x].lits.len() as u64 {
                let lit = vars[x].lits[a as usize];
                if lit as i64 == neg {
                    proof {
                        assert(x as int == terms@[i as int].var as int);
                        assert(a == t@[i as int]);
                        assert((a as usize) as int == a as int);
                        assert(lit == vars@[x as int].lits@[a as int]);
                        assert(term_lit_defined(vars@, terms@, t@, i as int));
                        assert(term_lit(vars@, terms@, t@, i as int) == lit as int);
                        assert(term_lit(vars@, terms@, t@, i as int) == -(l as int));
                    }
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

fn forbids_exec(vars: &Vec<FieldVar>, terms: &Vec<Term>, t: &Vec<u64>, c: &Vec<i32>) -> (r: bool)
    ensures
        r ==> forbids(vars@, terms@, t@, c@),
{
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c.len(),
            forall|q: int| 0 <= q < k ==> #[trigger] negates_some(vars@, terms@, t@, c@[q] as int),
        decreases c.len() - k,
    {
        if !negates_some_exec(vars, terms, t, c[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// Walk the tuples that extend `t`, in lexicographic order; each one that
/// violates the equation consumes the next hint, which must name a clause
/// that forbids it.
fn walk(
    f: &Vec<Vec<i32>>,
    vars: &Vec<FieldVar>,
    p: u64,
    e: &Equation,
    t: &mut Vec<u64>,
    pos: &mut usize,
) -> (ok: bool)
    requires
        p >= 2,
        old(t).len() <= e.terms.len(),
        forall|i: int| 0 <= i < old(t).len() ==> (#[trigger] old(t)@[i]) < p,
        *old(pos) <= e.hints.len(),
    ensures
        final(t)@ == old(t)@,
        *final(pos) <= e.hints.len(),
        ok ==> forall|s: Seq<u64>|
            tuple_in_range(s, p as nat, e.terms.len() as nat) && s.subrange(0, old(t).len() as int)
                == old(t)@ ==> #[trigger] tuple_covered(f@, vars@, e.terms@, e.rhs, p as nat, s),
    decreases e.terms.len() - old(t).len(),
{
    let k = e.terms.len();
    if t.len() == k {
        let d = dot_mod(&e.terms, t, p);
        if d == e.rhs % p {
            proof {
                assert forall|s: Seq<u64>|
                    tuple_in_range(s, p as nat, k as nat) && s.subrange(0, t.len() as int)
                        == t@ implies #[trigger] tuple_covered(f@, vars@, e.terms@, e.rhs, p as nat, s) by {
                    assert(s =~= s.subrange(0, t.len() as int));
                }
            }
            return true;
        }
        if *pos >= e.hints.len() {
            return false;
        }
        let h = e.hints[*pos];
        *pos = *pos + 1;
        if h == 0 || h > f.len() {
            return false;
        }
        let ok = forbids_exec(vars, &e.terms, t, &f[h - 1]);
        proof {
            if ok {
                assert forall|s: Seq<u64>|
                    tuple_in_range(s, p as nat, k as nat) && s.subrange(0, t.len() as int)
                        == t@ implies #[trigger] tuple_covered(f@, vars@, e.terms@, e.rhs, p as nat, s) by {
                    assert(s =~= s.subrange(0, t.len() as int));
                    assert(forbids(vars@, e.terms@, s, f@[h - 1]@));
                }
            }
        }
        return ok;
    }
    let ghost t0 = t@;
    let ghost n = t0.len() as int;
    let mut a: u64 = 0;
    while a < p
        invariant
            p >= 2,
            t@ == t0,
            t0 == old(t)@,
            n == t0.len(),
            n < k,
            k == e.terms.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] t0[i]) < p,
            *pos <= e.hints.len(),
            forall|s: Seq<u64>|
                tuple_in_range(s, p as nat, k as nat) && s.subrange(0, n) == t0 && s[n] < a
                    ==> #[trigger] tuple_covered(f@, vars@, e.terms@, e.rhs, p as nat, s),
        decreases p - a,
    {
        t.push(a);
        proof {
            assert forall|i: int| 0 <= i < t@.len() implies (#[trigger] t@[i]) < p by {
                if i < n {
                    assert(t@[i] == t0[i]);
                }
            }
        }
        let ok = walk(f, vars, p, e, t, pos);
        let ghost t1 = t@;
        t.pop();
        proof {
            assert(t1 == t0.push(a));
            assert(t@ =~= t0);
        }
        if !ok {
            return false;
        }
        proof {
            assert forall|s: Seq<u64>|
                tuple_in_range(s, p as nat, k as nat) && s.subrange(0, n) == t0 && s[n] < a + 1 implies #[trigger] tuple_covered(
                f@,
                vars@,
                e.terms@,
                e.rhs,
                p as nat,
                s,
            ) by {
                if s[n] == a {
                    assert(s.subrange(0, n + 1) =~= t0.push(a));
                }
            }
        }
        a += 1;
    }
    proof {
        assert forall|s: Seq<u64>|
            tuple_in_range(s, p as nat, k as nat) && s.subrange(0, n) == t0 implies #[trigger] tuple_covered(
            f@,
            vars@,
            e.terms@,
            e.rhs,
            p as nat,
            s,
        ) by {
            assert(s[n] < p);
        }
    }
    true
}

/// An equation's variables exist and every violating tuple is forbidden by a
/// clause, the hints used up exactly.
fn check_eq(f: &Vec<Vec<i32>>, vars: &Vec<FieldVar>, p: u64, e: &Equation) -> (r: bool)
    requires
        p >= 2,
    ensures
        r ==> eq_ok(f@, vars@, p as nat, *e),
{
    let mut i: usize = 0;
    while i < e.terms.len()
        invariant
            i <= e.terms.len(),
            forall|q: int| 0 <= q < i ==> (#[trigger] e.terms@[q].var as int) < vars.len(),
        decreases e.terms.len() - i,
    {
        if e.terms[i].var >= vars.len() {
            return false;
        }
        i += 1;
    }
    let mut t: Vec<u64> = Vec::new();
    let mut pos: usize = 0;
    let ok = walk(f, vars, p, e, &mut t, &mut pos);
    if !ok || pos != e.hints.len() {
        return false;
    }
    proof {
        assert forall|s: Seq<u64>| tuple_in_range(s, p as nat, e.terms.len() as nat) implies #[trigger] tuple_covered(
            f@,
            vars@,
            e.terms@,
            e.rhs,
            p as nat,
            s,
        ) by {
            assert(s.subrange(0, 0) =~= Seq::<u64>::empty());
        }
    }
    true
}

// ---------------------------------------------------------------------------
// The refutation: the multiplied equations summed

/// `sum acc_x * val(x)` over the first `n` variables.
pub open spec fn lin(acc: Seq<u64>, val: spec_fn(int) -> int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        lin(acc, val, (n - 1) as nat) + (acc[n - 1] as int) * val(n - 1)
    }
}

/// `sum coef_i * val(var_i)` over the first `n` terms.
pub open spec fn eq_dot(terms: Seq<Term>, val: spec_fn(int) -> int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        eq_dot(terms, val, (n - 1) as nat) + (terms[n - 1].coef as int) * val(terms[n - 1].var as int)
    }
}

/// The left-hand sides of the first `m` equations, multiplied and summed.
pub open spec fn combo_lhs(eqs: Seq<Equation>, val: spec_fn(int) -> int, m: nat) -> int
    decreases m,
{
    if m == 0 {
        0
    } else {
        combo_lhs(eqs, val, (m - 1) as nat) + (eqs[m - 1].mult as int) * eq_dot(
            eqs[m - 1].terms@,
            val,
            eqs[m - 1].terms.len() as nat,
        )
    }
}

/// The right-hand sides of the first `m` equations, multiplied and summed.
pub open spec fn combo_rhs(eqs: Seq<Equation>, m: nat) -> int
    decreases m,
{
    if m == 0 {
        0
    } else {
        combo_rhs(eqs, (m - 1) as nat) + (eqs[m - 1].mult as int) * (eqs[m - 1].rhs as int)
    }
}

proof fn lemma_lin_update(acc: Seq<u64>, x: int, v: u64, val: spec_fn(int) -> int, n: nat)
    requires
        0 <= x < acc.len(),
        n <= acc.len(),
    ensures
        lin(acc.update(x, v), val, n) == lin(acc, val, n) + (if x < n {
            (v as int - acc[x] as int) * val(x)
        } else {
            0
        }),
    decreases n,
{
    if n > 0 {
        lemma_lin_update(acc, x, v, val, (n - 1) as nat);
        if x == n - 1 {
            assert((v as int) * val(x) == (acc[x] as int) * val(x) + (v as int - acc[x] as int) * val(x))
                by (nonlinear_arith);
        }
    }
}

proof fn lemma_lin_zero(acc: Seq<u64>, val: spec_fn(int) -> int, n: nat)
    requires
        n <= acc.len(),
        forall|x: int| 0 <= x < acc.len() ==> #[trigger] acc[x] == 0,
    ensures
        lin(acc, val, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_lin_zero(acc, val, (n - 1) as nat);
        assert(acc[n - 1] == 0);
    }
}

/// The coefficient totals and the right-hand side, multiplied and summed
/// modulo `p`.  For every valuation the totals weigh the variables as the
/// multiplied left-hand sides do, modulo `p`.
fn combine(p: u64, nvars: usize, eqs: &Vec<Equation>) -> (res: (Vec<u64>, u64))
    requires
        p >= 2,
        forall|e: int, i: int|
            0 <= e < eqs.len() && 0 <= i < eqs@[e].terms.len() ==> (#[trigger] eqs@[e].terms@[i].var) < nvars,
    ensures
        res.0.len() == nvars,
        res.1 < p,
        forall|val: spec_fn(int) -> int|
            #[trigger] cong(lin(res.0@, val, nvars as nat), combo_lhs(eqs@, val, eqs.len() as nat), p as int),
        cong(res.1 as int, combo_rhs(eqs@, eqs.len() as nat), p as int),
{
    let mut acc: Vec<u64> = Vec::new();
    while acc.len() < nvars
        invariant
            acc.len() <= nvars,
            forall|x: int| 0 <= x < acc.len() ==> #[trigger] acc@[x] == 0,
        decreases nvars - acc.len(),
    {
        acc.push(0);
    }
    proof {
        assert forall|val: spec_fn(int) -> int|
            #[trigger] cong(lin(acc@, val, nvars as nat), combo_lhs(eqs@, val, 0), p as int) by {
            lemma_lin_zero(acc@, val, nvars as nat);
            lemma_cong_refl(0, p as int);
        }
        lemma_cong_refl(0, p as int);
    }
    let mut r: u64 = 0;
    let mut ei: usize = 0;
    while ei < eqs.len()
        invariant
            p >= 2,
            ei <= eqs.len(),
            acc.len() == nvars,
            r < p,
            forall|e: int, i: int|
                0 <= e < eqs.len() && 0 <= i < eqs@[e].terms.len() ==> (#[trigger] eqs@[e].terms@[i].var) < nvars,
            forall|val: spec_fn(int) -> int|
                #[trigger] cong(lin(acc@, val, nvars as nat), combo_lhs(eqs@, val, ei as nat), p as int),
            cong(r as int, combo_rhs(eqs@, ei as nat), p as int),
        decreases eqs.len() - ei,
    {
        let e = &eqs[ei];
        let m = e.mult;
        let ghost acc0 = acc@;
        let mut ti: usize = 0;
        proof {
            assert forall|val: spec_fn(int) -> int|
                #[trigger] cong(
                    lin(acc@, val, nvars as nat),
                    lin(acc0, val, nvars as nat) + (m as int) * eq_dot(e.terms@, val, 0),
                    p as int,
                ) by {
                assert(eq_dot(e.terms@, val, 0) == 0);
                lemma_cong_refl(lin(acc@, val, nvars as nat), p as int);
            }
        }
        while ti < e.terms.len()
            invariant
                p >= 2,
                ti <= e.terms.len(),
                acc.len() == nvars,
                ei < eqs.len(),
                e == eqs@[ei as int],
                forall|i: int| 0 <= i < e.terms.len() ==> (#[trigger] e.terms@[i].var) < nvars,
                forall|val: spec_fn(int) -> int|
                    #[trigger] cong(
                        lin(acc@, val, nvars as nat),
                        lin(acc0, val, nvars as nat) + (m as int) * eq_dot(e.terms@, val, ti as nat),
                        p as int,
                    ),
            decreases e.terms.len() - ti,
        {
            let x = e.terms[ti].var;
            let c = e.terms[ti].coef;
            let old_v = acc[x];
            assert((m as int) * (c as int) + (old_v as int) <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff)
                by (nonlinear_arith)
                requires
                    m <= 0xffff_ffff_ffff_ffff,
                    c <= 0xffff_ffff_ffff_ffff,
                    old_v <= 0xffff_ffff_ffff_ffff,
            ;
            let new_v: u64 = (((old_v as u128) + (m as u128) * (c as u128)) % (p as u128)) as u64;
            let ghost acc1 = acc@;
            acc.set(x, new_v);
            proof {
                let pp = p as int;
                assert forall|val: spec_fn(int) -> int|
                    #[trigger] cong(
                        lin(acc@, val, nvars as nat),
                        lin(acc0, val, nvars as nat) + (m as int) * eq_dot(e.terms@, val, (ti + 1) as nat),
                        pp,
                    ) by {
                    let vx = val(x as int);
                    lemma_lin_update(acc1, x as int, new_v, val, nvars as nat);
                    // new_v is congruent to old_v + m * c
                    lemma_cong_mod((old_v as int) + (m as int) * (c as int), pp);
                    // so (new_v - old_v) * vx is congruent to m * c * vx
                    let dlt = (new_v as int) - (old_v as int);
                    lemma_cong_refl(-(old_v as int), pp);
                    lemma_cong_add(new_v as int, (old_v as int) + (m as int) * (c as int), -(old_v as int), -(old_v as int), pp);
                    assert(dlt == (new_v as int) + -(old_v as int));
                    assert((m as int) * (c as int) == ((old_v as int) + (m as int) * (c as int)) + -(old_v as int));
                    lemma_cong_mul(dlt, (m as int) * (c as int), vx, pp);
                    // lin(acc) = lin(acc1) + dlt * vx
                    lemma_cong_refl(lin(acc1, val, nvars as nat), pp);
                    lemma_cong_add(
                        lin(acc1, val, nvars as nat),
                        lin(acc1, val, nvars as nat),
                        vx * dlt,
                        vx * ((m as int) * (c as int)),
                        pp,
                    );
                    assert(lin(acc@, val, nvars as nat) == lin(acc1, val, nvars as nat) + dlt * vx);
                    assert(dlt * vx == vx * dlt) by (nonlinear_arith);
                    // lin(acc1) is congruent to lin(acc0) + m * eq_dot(ti)
                    assert(cong(
                        lin(acc1, val, nvars as nat),
                        lin(acc0, val, nvars as nat) + (m as int) * eq_dot(e.terms@, val, ti as nat),
                        pp,
                    ));
                    lemma_cong_refl(vx * ((m as int) * (c as int)), pp);
                    lemma_cong_add(
                        lin(acc1, val, nvars as nat),
                        lin(acc0, val, nvars as nat) + (m as int) * eq_dot(e.terms@, val, ti as nat),
                        vx * ((m as int) * (c as int)),
                        vx * ((m as int) * (c as int)),
                        pp,
                    );
                    assert((m as int) * eq_dot(e.terms@, val, ti as nat) + vx * ((m as int) * (c as int)) == (m as int)
                        * eq_dot(e.terms@, val, (ti + 1) as nat)) by (nonlinear_arith)
                        requires
                            eq_dot(e.terms@, val, (ti + 1) as nat) == eq_dot(e.terms@, val, ti as nat) + (c as int) * vx,
                    ;
                    lemma_cong_trans(
                        lin(acc@, val, nvars as nat),
                        lin(acc1, val, nvars as nat) + vx * ((m as int) * (c as int)),
                        lin(acc0, val, nvars as nat) + (m as int) * eq_dot(e.terms@, val, (ti + 1) as nat),
                        pp,
                    );
                }
            }
            ti += 1;
        }
        assert((m as int) * (e.rhs as int) + (r as int) <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff)
            by (nonlinear_arith)
            requires
                m <= 0xffff_ffff_ffff_ffff,
                e.rhs <= 0xffff_ffff_ffff_ffff,
                r <= 0xffff_ffff_ffff_ffff,
        ;
        let new_r: u64 = (((r as u128) + (m as u128) * (e.rhs as u128)) % (p as u128)) as u64;
        proof {
            let pp = p as int;
            // the totals
            assert forall|val: spec_fn(int) -> int|
                #[trigger] cong(lin(acc@, val, nvars as nat), combo_lhs(eqs@, val, (ei + 1) as nat), pp) by {
                lemma_cong_refl((m as int) * eq_dot(e.terms@, val, e.terms.len() as nat), pp);
                assert(cong(lin(acc0, val, nvars as nat), combo_lhs(eqs@, val, ei as nat), pp));
                lemma_cong_add(
                    lin(acc0, val, nvars as nat),
                    combo_lhs(eqs@, val, ei as nat),
                    (m as int) * eq_dot(e.terms@, val, e.terms.len() as nat),
                    (m as int) * eq_dot(e.terms@, val, e.terms.len() as nat),
                    pp,
                );
                lemma_cong_trans(
                    lin(acc@, val, nvars as nat),
                    lin(acc0, val, nvars as nat) + (m as int) * eq_dot(e.terms@, val, e.terms.len() as nat),
                    combo_lhs(eqs@, val, (ei + 1) as nat),
                    pp,
                );
            }
            // the right-hand side
            lemma_cong_mod((r as int) + (m as int) * (e.rhs as int), pp);
            lemma_cong_refl((m as int) * (e.rhs as int), pp);
            lemma_cong_add(r as int, combo_rhs(eqs@, ei as nat), (m as int) * (e.rhs as int), (m as int) * (e.rhs as int), pp);
            lemma_cong_trans(
                new_r as int,
                (r as int) + (m as int) * (e.rhs as int),
                combo_rhs(eqs@, (ei + 1) as nat),
                pp,
            );
        }
        r = new_r;
        ei += 1;
    }
    (acc, r)
}

// ---------------------------------------------------------------------------
// Soundness

/// In a model, each field variable's value: the index of a true literal.
pub open spec fn model_val(a: Assignment, vars: Seq<FieldVar>, p: nat) -> spec_fn(int) -> int {
    |x: int| choose|i: int| 0 <= i < p && lit_true(a, vars[x].lits@[i] as int)
}

proof fn lemma_model_val(a: Assignment, f: Seq<Vec<i32>>, vars: Seq<FieldVar>, p: nat, x: int)
    requires
        satisfies(a, cnf_view(f)),
        0 <= x < vars.len(),
        var_ok(f, p, vars[x]),
    ensures
        0 <= model_val(a, vars, p)(x) < p,
        lit_true(a, vars[x].lits@[model_val(a, vars, p)(x)] as int),
{
    assert(has_true(a, vars[x].lits@));
    let i = choose|i: int| 0 <= i < vars[x].lits@.len() && #[trigger] lit_true(a, vars[x].lits@[i] as int);
    assert(0 <= i < p && lit_true(a, vars[x].lits@[i] as int));
}

proof fn lemma_dot_is_eq_dot(terms: Seq<Term>, t: Seq<u64>, val: spec_fn(int) -> int, n: nat)
    requires
        n <= terms.len(),
        n <= t.len(),
        forall|i: int| 0 <= i < n ==> (#[trigger] t[i] as int) == val(terms[i].var as int),
    ensures
        dot(terms, t, n) == eq_dot(terms, val, n),
    decreases n,
{
    if n > 0 {
        lemma_dot_is_eq_dot(terms, t, val, (n - 1) as nat);
        assert(t[n - 1] as int == val(terms[n - 1].var as int));
    }
}

/// In a model every equation holds.
proof fn lemma_eq_holds(a: Assignment, f: Seq<Vec<i32>>, vars: Seq<FieldVar>, p: nat, e: Equation)
    requires
        p >= 2,
        satisfies(a, cnf_view(f)),
        forall|x: int| 0 <= x < vars.len() ==> #[trigger] var_ok(f, p, vars[x]),
        eq_ok(f, vars, p, e),
    ensures
        cong(eq_dot(e.terms@, model_val(a, vars, p), e.terms.len() as nat), e.rhs as int, p as int),
{
    let val = model_val(a, vars, p);
    let k = e.terms.len();
    let t = Seq::new(k as nat, |i: int| val(e.terms@[i].var as int) as u64);
    assert forall|i: int| 0 <= i < k implies (#[trigger] t[i] as int) < p && (t[i] as int) == val(
        e.terms@[i].var as int,
    ) by {
        let x = e.terms@[i].var as int;
        assert((e.terms@[i].var as int) < vars.len());
        assert(var_ok(f, p, vars[x]));
        lemma_model_val(a, f, vars, p, x);
    }
    assert(tuple_in_range(t, p, k as nat));
    assert(tuple_covered(f, vars, e.terms@, e.rhs, p, t));
    if violates(e.terms@, e.rhs, t, p) {
        let j = choose|j: int| 0 <= j < f.len() && #[trigger] forbids(vars, e.terms@, t, f[j]@);
        assert forall|q: int| 0 <= q < f[j]@.len() implies !lit_true(a, #[trigger] f[j]@[q] as int) by {
            let l = f[j]@[q] as int;
            assert(negates_some(vars, e.terms@, t, l));
            let i = choose|i: int| term_lit_defined(vars, e.terms@, t, i) && #[trigger] term_lit(vars, e.terms@, t, i) == -l;
            let x = e.terms@[i].var as int;
            assert(var_ok(f, p, vars[x]));
            lemma_model_val(a, f, vars, p, x);
            assert(lit_true(a, term_lit(vars, e.terms@, t, i)));
            lemma_neg_not_both(a, l);
        }
        lemma_false_clause(a, f, j);
    }
    lemma_dot_is_eq_dot(e.terms@, t, val, k as nat);
    lemma_cong_of_mod_eq(dot(e.terms@, t, k as nat), e.rhs as int, p as int);
}

/// In a model the multiplied left-hand sides and right-hand sides agree.
proof fn lemma_combo(eqs: Seq<Equation>, val: spec_fn(int) -> int, p: int, m: nat)
    requires
        p > 0,
        m <= eqs.len(),
        forall|e: int|
            0 <= e < eqs.len() ==> #[trigger] cong(
                eq_dot(eqs[e].terms@, val, eqs[e].terms.len() as nat),
                eqs[e].rhs as int,
                p,
            ),
    ensures
        cong(combo_lhs(eqs, val, m), combo_rhs(eqs, m), p),
    decreases m,
{
    if m == 0 {
        lemma_cong_refl(0, p);
    } else {
        lemma_combo(eqs, val, p, (m - 1) as nat);
        let e = eqs[m - 1];
        assert(cong(eq_dot(e.terms@, val, e.terms.len() as nat), e.rhs as int, p));
        lemma_cong_mul(eq_dot(e.terms@, val, e.terms.len() as nat), e.rhs as int, e.mult as int, p);
        lemma_cong_add(
            combo_lhs(eqs, val, (m - 1) as nat),
            combo_rhs(eqs, (m - 1) as nat),
            (e.mult as int) * eq_dot(e.terms@, val, e.terms.len() as nat),
            (e.mult as int) * (e.rhs as int),
            p,
        );
    }
}

proof fn lemma_linp_sound(f: Seq<Vec<i32>>, c: Cert, acc: Seq<u64>, r: u64)
    requires
        c.p >= 2,
        forall|x: int| 0 <= x < c.vars.len() ==> #[trigger] var_ok(f, c.p as nat, c.vars@[x]),
        forall|e: int| 0 <= e < c.eqs.len() ==> #[trigger] eq_ok(f, c.vars@, c.p as nat, c.eqs@[e]),
        acc.len() == c.vars.len(),
        forall|x: int| 0 <= x < acc.len() ==> #[trigger] acc[x] == 0,
        0 < r < c.p,
        forall|val: spec_fn(int) -> int|
            #[trigger] cong(lin(acc, val, c.vars.len() as nat), combo_lhs(c.eqs@, val, c.eqs.len() as nat), c.p as int),
        cong(r as int, combo_rhs(c.eqs@, c.eqs.len() as nat), c.p as int),
    ensures
        unsatisfiable(cnf_view(f)),
{
    let p = c.p as int;
    assert forall|a: Assignment| !#[trigger] satisfies(a, cnf_view(f)) by {
        if satisfies(a, cnf_view(f)) {
            let val = model_val(a, c.vars@, c.p as nat);
            assert forall|e: int| 0 <= e < c.eqs.len() implies #[trigger] cong(
                eq_dot(c.eqs@[e].terms@, val, c.eqs@[e].terms.len() as nat),
                c.eqs@[e].rhs as int,
                p,
            ) by {
                assert(eq_ok(f, c.vars@, c.p as nat, c.eqs@[e]));
                lemma_eq_holds(a, f, c.vars@, c.p as nat, c.eqs@[e]);
            }
            let m = c.eqs.len() as nat;
            lemma_combo(c.eqs@, val, p, m);
            lemma_lin_zero(acc, val, c.vars.len() as nat);
            assert(cong(lin(acc, val, c.vars.len() as nat), combo_lhs(c.eqs@, val, m), p));
            // r ~ rhs ~ lhs ~ lin(acc) = 0
            lemma_cong_sym(combo_lhs(c.eqs@, val, m), combo_rhs(c.eqs@, m), p);
            lemma_cong_trans(r as int, combo_rhs(c.eqs@, m), combo_lhs(c.eqs@, val, m), p);
            lemma_cong_sym(lin(acc, val, c.vars.len() as nat), combo_lhs(c.eqs@, val, m), p);
            lemma_cong_trans(r as int, combo_lhs(c.eqs@, val, m), lin(acc, val, c.vars.len() as nat), p);
            lemma_cong_small_zero(r as int, p);
        }
    }
}

/// The checker.  `true` means the formula is unsatisfiable.
pub fn check(f: &Vec<Vec<i32>>, c: &Cert) -> (r: bool)
    ensures
        r ==> unsatisfiable(cnf_view(f@)),
{
    if c.p < 2 {
        return false;
    }
    let mut i: usize = 0;
    while i < c.vars.len()
        invariant
            i <= c.vars.len(),
            forall|x: int| 0 <= x < i ==> #[trigger] var_ok(f@, c.p as nat, c.vars@[x]),
        decreases c.vars.len() - i,
    {
        if !check_var(f, c.p, &c.vars[i]) {
            return false;
        }
        i += 1;
    }
    let mut ei: usize = 0;
    while ei < c.eqs.len()
        invariant
            c.p >= 2,
            ei <= c.eqs.len(),
            forall|e: int| 0 <= e < ei ==> #[trigger] eq_ok(f@, c.vars@, c.p as nat, c.eqs@[e]),
        decreases c.eqs.len() - ei,
    {
        if !check_eq(f, &c.vars, c.p, &c.eqs[ei]) {
            return false;
        }
        ei += 1;
    }
    proof {
        assert forall|e: int, i: int|
            0 <= e < c.eqs.len() && 0 <= i < c.eqs@[e].terms.len() implies (#[trigger] c.eqs@[e].terms@[i].var)
            < c.vars.len() by {
            assert(eq_ok(f@, c.vars@, c.p as nat, c.eqs@[e]));
        }
    }
    let (acc, r) = combine(c.p, c.vars.len(), &c.eqs);
    let mut x: usize = 0;
    while x < acc.len()
        invariant
            x <= acc.len(),
            forall|q: int| 0 <= q < x ==> #[trigger] acc@[q] == 0,
        decreases acc.len() - x,
    {
        if acc[x] != 0 {
            return false;
        }
        x += 1;
    }
    if r == 0 {
        return false;
    }
    proof {
        lemma_linp_sound(f@, *c, acc@, r);
    }
    true
}

} // verus!

// ---------------------------------------------------------------------------
// The certificate reader and the command line, not verified and not trusted

fn nat(w: &str) -> Result<u64, String> {
    parse_nat(w).ok_or_else(|| format!("not a number: {w}"))
}

fn index(w: &str) -> Result<usize, String> {
    nat(w).and_then(|n| usize::try_from(n).map_err(|_| format!("too large: {w}")))
}

fn parse_cert(text: &str) -> Result<Cert, String> {
    let lines: Vec<&str> = text
        .split('\n')
        .map(|l| l.trim_matches(|c: char| c.is_ascii_whitespace()))
        .filter(|l| !l.is_empty() && !l.starts_with('c'))
        .collect();
    let Some((head, rest)) = lines.split_first() else {
        return Err("empty certificate".to_string());
    };
    let hw: Vec<&str> = words(head).collect();
    if hw.len() != 5 || hw[0] != "linp" || hw[1] != "1" {
        return Err("expected the header `linp 1 <p> <variables> <equations>`".to_string());
    }
    let p = nat(hw[2]).map_err(|_| "bad modulus".to_string())?;
    let nv = index(hw[3]).map_err(|_| "bad variable count".to_string())?;
    let ne = index(hw[4]).map_err(|_| "bad equation count".to_string())?;
    let mut vars: Vec<FieldVar> = Vec::new();
    let mut eqs: Vec<Equation> = Vec::new();
    for line in rest {
        let ws: Vec<&str> = words(line).collect();
        match ws.first() {
            Some(&"v") if ws.len() >= 2 => {
                let alo = index(ws[1]).map_err(|_| format!("bad clause index in: {line}"))?;
                let mut lits = Vec::new();
                for w in &ws[2..] {
                    let l = parse_int(w)
                        .and_then(|x| i32::try_from(x).ok())
                        .ok_or_else(|| format!("bad literal in: {line}"))?;
                    lits.push(l);
                }
                vars.push(FieldVar { alo, lits });
            }
            Some(&"e") => {
                let ns: Vec<u64> = ws[1..].iter().map(|w| nat(w)).collect::<Result<_, _>>()?;
                if ns.len() < 3 {
                    return Err(format!("short e line: {line}"));
                }
                let (mult, rhs, k) = (ns[0], ns[1], ns[2]);
                let k = usize::try_from(k).map_err(|_| format!("too many terms: {line}"))?;
                let tail = &ns[3..];
                if tail.len() / 2 < k {
                    return Err("an e line is shorter than its terms".to_string());
                }
                let mut terms = Vec::new();
                for i in 0..k {
                    let x = tail[2 * i];
                    if x == 0 {
                        return Err("field variables are numbered from 1".to_string());
                    }
                    let var = usize::try_from(x - 1).map_err(|_| format!("too large: {x}"))?;
                    terms.push(Term { var, coef: tail[2 * i + 1] });
                }
                let mut hints = Vec::new();
                for &h in &tail[2 * k..] {
                    hints.push(usize::try_from(h).map_err(|_| format!("too large: {h}"))?);
                }
                eqs.push(Equation { mult, rhs, terms, hints });
            }
            _ => return Err(format!("unknown line: {line}")),
        }
    }
    if vars.len() != nv || eqs.len() != ne {
        return Err("the header's counts do not match the lines".to_string());
    }
    Ok(Cert { p, vars, eqs })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: linp_check_rs FORMULA.cnf CERTIFICATE");
        std::process::exit(2);
    }
    let read = |path: &str| match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: {e}");
            std::process::exit(2);
        }
    };
    let (cnf_text, cert_text) = (read(&args[1]), read(&args[2]));
    match (parse_cnf(&cnf_text), parse_cert(&cert_text)) {
        (Ok(f), Ok(c)) => {
            if check(&f, &c) {
                println!(
                    "c linp_check_rs: {} clauses, modulus {}, {} field variables, {} equations",
                    f.len(),
                    c.p,
                    c.vars.len(),
                    c.eqs.len()
                );
                println!("s VERIFIED UNSAT");
                std::process::exit(0);
            } else {
                println!("s NOT VERIFIED");
                std::process::exit(1);
            }
        }
        (Err(e), _) => {
            eprintln!("formula: {e}");
            std::process::exit(2);
        }
        (_, Err(e)) => {
            eprintln!("certificate: {e}");
            std::process::exit(2);
        }
    }
}

// Copyright (c) 2026 Greg Sidebottom. Released under Apache 2.0.
//
//! The ESIM checker, verified with Verus.
//!
//! [`check`] accepts the certificates `proof/EsimCheck.lean` accepts, and is
//! verified to satisfy
//!
//!     ensures r ==> unsatisfiable(cnf_view(f@))
//!
//! with the formula semantics of [`crate::cnf`].  [`check_static`] is its
//! first part, the checks that need no sweep.  [`check_threads`] is `check`
//! with the sweep divided among threads, verified to satisfy the same
//! condition.
//!
//! An ESIM certificate names
//!
//! 1. constants: literals true in every model, in an order in which each is
//!    forced by a clause of the formula whose other literals are false by the
//!    constants before it;
//! 2. inputs: the variables whose `2^n` patterns are tried;
//! 3. gates, in evaluation order: `out` is a function of four earlier
//!    variables given by a 16-entry truth table, justified by clauses of the
//!    formula that force `out` to the table's value under each assignment of
//!    the arguments;
//! 4. test clauses: clauses of the formula over inputs, constants and gate
//!    outputs.
//!
//! The checker verifies the constants and the gates against the formula,
//! then evaluates the gates on every input pattern, 64 patterns to a machine
//! word, and requires that some test clause is false under each.  A model
//! of the formula would fix an input pattern; the gates would reproduce the
//! model's values; and the model would make that test clause false.
//!
//! The certificate reader [`parse_esim`] is not verified and not trusted:
//! the theorem holds for every certificate, so a misread certificate can
//! only fail to check.

use crate::cnf::*;
#[allow(unused_imports)] // used by the proofs, erased in a cargo build
use vstd::arithmetic::div_mod::*;
#[allow(unused_imports)] // used by the proofs, erased in a cargo build
use vstd::arithmetic::power2::*;
use std::sync::Arc;
use vstd::atomic_ghost::*;
use vstd::prelude::*;
use vstd::thread::*;

verus! {

/// A constant: a literal and the 1-based index of the clause that forces it.
pub struct Const {
    pub lit: i32,
    pub clause: usize,
}

/// `out` is the function with truth table `tt` of `a`, `b`, `c` and `d`:
/// bit `a + 2b + 4c + 8d` of `tt`.  `clauses` are 1-based clause indices.
pub struct Gate {
    pub out: usize,
    pub a: usize,
    pub b: usize,
    pub c: usize,
    pub d: usize,
    pub tt: u64,
    pub clauses: Vec<usize>,
}

pub struct Cert {
    /// Every variable the certificate names is at most `nv`.
    pub nv: usize,
    pub consts: Vec<Const>,
    pub inputs: Vec<usize>,
    pub gates: Vec<Gate>,
    /// 1-based indices of the clauses tested on every pattern.
    pub tests: Vec<usize>,
}

pub open spec fn all_ones() -> u64 {
    0xffff_ffff_ffff_ffffu64
}

// ---------------------------------------------------------------------------
// Gate functions

/// Bit `j` of a word.
pub open spec fn wbit(x: u64, j: u64) -> bool {
    (x >> j) & 1u64 == 1u64
}

pub open spec fn sel(x: bool, w: u64) -> u64 {
    if x {
        w
    } else {
        0u64
    }
}

pub open spec fn idx4(va: bool, vb: bool, vc: bool, vd: bool) -> u64 {
    sel(va, 1u64) | sel(vb, 2u64) | sel(vc, 4u64) | sel(vd, 8u64)
}

/// The gate function: entry `a + 2b + 4c + 8d` of the table.
pub open spec fn eval(tt: u64, va: bool, vb: bool, vc: bool, vd: bool) -> bool {
    (tt >> idx4(va, vb, vc, vd)) & 1u64 == 1u64
}

/// Nibble `q` of a table: the function of `a` and `b` for `c + 2d = q`.
pub open spec fn nib(tt: u64, q: int) -> u64 {
    if q == 0 {
        tt & 15u64
    } else if q == 1 {
        (tt >> 4u64) & 15u64
    } else if q == 2 {
        (tt >> 8u64) & 15u64
    } else {
        (tt >> 12u64) & 15u64
    }
}

/// Coefficient `k` of the algebraic normal form of the two-argument
/// function `t`, as a mask: `t(a, b) = c0 ^ c1 a ^ c2 b ^ c3 ab`.
pub open spec fn anf_coef(t: u64, k: int) -> u64 {
    if k == 0 {
        t & 1u64
    } else if k == 1 {
        (t ^ (t >> 1u64)) & 1u64
    } else if k == 2 {
        (t ^ (t >> 2u64)) & 1u64
    } else {
        (t ^ (t >> 1u64) ^ (t >> 2u64) ^ (t >> 3u64)) & 1u64
    }
}

pub open spec fn mask_of(x: u64) -> u64 {
    if x == 1u64 {
        0xffff_ffff_ffff_ffffu64
    } else {
        0u64
    }
}

/// The plan's mask `4q + k` for a table.
pub open spec fn plan_mask(tt: u64, i: int) -> u64 {
    mask_of(anf_coef(nib(tt, i / 4), i % 4))
}

/// 2: the table ignores `c` and `d`; 3: it ignores `d`; 4: otherwise.
pub open spec fn kind_of(tt: u64) -> u8 {
    if tt & 0xfffu64 == (tt >> 4u64) & 0xfffu64 {
        2u8
    } else if tt & 0xffu64 == (tt >> 8u64) & 0xffu64 {
        3u8
    } else {
        4u8
    }
}

proof fn lemma_anf_bit(t: u64, m0: u64, m1: u64, m2: u64, m3: u64, x: u64, y: u64, j: u64)
    requires
        t < 16,
        j < 64,
        m0 == mask_of(t & 1u64),
        m1 == mask_of((t ^ (t >> 1u64)) & 1u64),
        m2 == mask_of((t ^ (t >> 2u64)) & 1u64),
        m3 == mask_of((t ^ (t >> 1u64) ^ (t >> 2u64) ^ (t >> 3u64)) & 1u64),
    ensures
        ((m0 ^ (m1 & x) ^ (m2 & y) ^ (m3 & (x & y))) >> j) & 1u64 == (t >> (((x >> j) & 1u64) | (((y >> j)
            & 1u64) << 1u64))) & 1u64,
{
    let c0 = t & 1u64;
    let c1 = (t ^ (t >> 1u64)) & 1u64;
    let c2 = (t ^ (t >> 2u64)) & 1u64;
    let c3 = (t ^ (t >> 1u64) ^ (t >> 2u64) ^ (t >> 3u64)) & 1u64;
    assert(m0 == if c0 == 1u64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
    assert(m1 == if c1 == 1u64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
    assert(m2 == if c2 == 1u64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
    assert(m3 == if c3 == 1u64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
    assert(((m0 ^ (m1 & x) ^ (m2 & y) ^ (m3 & (x & y))) >> j) & 1u64 == (t >> (((x >> j) & 1u64) | (((y >> j)
        & 1u64) << 1u64))) & 1u64) by (bit_vector)
        requires
            t < 16,
            j < 64,
            c0 == t & 1u64,
            c1 == (t ^ (t >> 1u64)) & 1u64,
            c2 == (t ^ (t >> 2u64)) & 1u64,
            c3 == (t ^ (t >> 1u64) ^ (t >> 2u64) ^ (t >> 3u64)) & 1u64,
            m0 == if c0 == 1u64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 },
            m1 == if c1 == 1u64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 },
            m2 == if c2 == 1u64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 },
            m3 == if c3 == 1u64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 },
    ;
}

proof fn lemma_mux_bit(f0: u64, f1: u64, z: u64, j: u64)
    requires
        j < 64,
    ensures
        ((f0 ^ (z & (f0 ^ f1))) >> j) & 1u64 == if (z >> j) & 1u64 == 1u64 {
            (f1 >> j) & 1u64
        } else {
            (f0 >> j) & 1u64
        },
{
    assert(((f0 ^ (z & (f0 ^ f1))) >> j) & 1u64 == if (z >> j) & 1u64 == 1u64 {
        (f1 >> j) & 1u64
    } else {
        (f0 >> j) & 1u64
    }) by (bit_vector)
        requires
            j < 64,
    ;
}

/// Entry `i + 4q` of a table is entry `i` of its nibble `q`.
proof fn lemma_nib_entry(tt: u64, xa: u64, xb: u64, xc: u64, xd: u64)
    requires
        tt < 65536,
        xa <= 1,
        xb <= 1,
        xc <= 1,
        xd <= 1,
    ensures
        (tt >> (xa | (xb << 1u64) | (xc << 2u64) | (xd << 3u64))) & 1u64 == (nib(tt, (xc + 2 * xd) as int) >> (
        xa | (xb << 1u64))) & 1u64,
{
    let n0 = tt & 15u64;
    let n1 = (tt >> 4u64) & 15u64;
    let n2 = (tt >> 8u64) & 15u64;
    let n3 = (tt >> 12u64) & 15u64;
    assert((tt >> (xa | (xb << 1u64) | (xc << 2u64) | (xd << 3u64))) & 1u64 == ((if xc == 0 && xd == 0 {
        n0
    } else if xc == 1 && xd == 0 {
        n1
    } else if xc == 0 && xd == 1 {
        n2
    } else {
        n3
    }) >> (xa | (xb << 1u64))) & 1u64) by (bit_vector)
        requires
            tt < 65536,
            xa <= 1,
            xb <= 1,
            xc <= 1,
            xd <= 1,
            n0 == tt & 15u64,
            n1 == (tt >> 4u64) & 15u64,
            n2 == (tt >> 8u64) & 15u64,
            n3 == (tt >> 12u64) & 15u64,
    ;
}

/// A table that ignores `c` and `d` has four equal nibbles; one that
/// ignores `d` has nibble 2 equal to 0 and 3 equal to 1.
proof fn lemma_kind_nibbles(tt: u64)
    requires
        tt < 65536,
    ensures
        kind_of(tt) == 2u8 ==> nib(tt, 1) == nib(tt, 0) && nib(tt, 2) == nib(tt, 0) && nib(tt, 3) == nib(tt, 0),
        kind_of(tt) == 3u8 ==> nib(tt, 2) == nib(tt, 0) && nib(tt, 3) == nib(tt, 1),
{
    assert(tt & 0xfffu64 == (tt >> 4u64) & 0xfffu64 ==> ((tt >> 4u64) & 15u64) == (tt & 15u64) && ((tt >> 8u64)
        & 15u64) == (tt & 15u64) && ((tt >> 12u64) & 15u64) == (tt & 15u64)) by (bit_vector)
        requires
            tt < 65536,
    ;
    assert(tt & 0xffu64 == (tt >> 8u64) & 0xffu64 ==> ((tt >> 8u64) & 15u64) == (tt & 15u64) && ((tt >> 12u64)
        & 15u64) == ((tt >> 4u64) & 15u64)) by (bit_vector)
        requires
            tt < 65536,
    ;
}

proof fn lemma_kind_ignores(tt: u64, va: bool, vb: bool, vc: bool, vd: bool)
    requires
        tt < 65536,
    ensures
        kind_of(tt) == 2u8 ==> eval(tt, va, vb, vc, vd) == eval(tt, va, vb, false, false),
        kind_of(tt) == 3u8 ==> eval(tt, va, vb, vc, vd) == eval(tt, va, vb, vc, false),
{
    lemma_kind_nibbles(tt);
    let xa = if va {
        1u64
    } else {
        0u64
    };
    let xb = if vb {
        1u64
    } else {
        0u64
    };
    let xc = if vc {
        1u64
    } else {
        0u64
    };
    let xd = if vd {
        1u64
    } else {
        0u64
    };
    assert(idx4(va, vb, vc, vd) == xa | (xb << 1u64) | (xc << 2u64) | (xd << 3u64)) by {
        assert((if va { 1u64 } else { 0u64 }) | (if vb { 2u64 } else { 0u64 }) | (if vc { 4u64 } else { 0u64 }) | (
        if vd { 8u64 } else { 0u64 }) == xa | (xb << 1u64) | (xc << 2u64) | (xd << 3u64)) by (bit_vector)
            requires
                xa == (if va { 1u64 } else { 0u64 }),
                xb == (if vb { 1u64 } else { 0u64 }),
                xc == (if vc { 1u64 } else { 0u64 }),
                xd == (if vd { 1u64 } else { 0u64 }),
        ;
    }
    assert(idx4(va, vb, false, false) == xa | (xb << 1u64) | (0u64 << 2u64) | (0u64 << 3u64)) by {
        assert((if va { 1u64 } else { 0u64 }) | (if vb { 2u64 } else { 0u64 }) | 0u64 | 0u64 == xa | (xb << 1u64) | (0u64
            << 2u64) | (0u64 << 3u64)) by (bit_vector)
            requires
                xa == (if va { 1u64 } else { 0u64 }),
                xb == (if vb { 1u64 } else { 0u64 }),
        ;
    }
    assert(idx4(va, vb, vc, false) == xa | (xb << 1u64) | (xc << 2u64) | (0u64 << 3u64)) by {
        assert((if va { 1u64 } else { 0u64 }) | (if vb { 2u64 } else { 0u64 }) | (if vc { 4u64 } else { 0u64 }) | 0u64
            == xa | (xb << 1u64) | (xc << 2u64) | (0u64 << 3u64)) by (bit_vector)
            requires
                xa == (if va { 1u64 } else { 0u64 }),
                xb == (if vb { 1u64 } else { 0u64 }),
                xc == (if vc { 1u64 } else { 0u64 }),
        ;
    }
    lemma_nib_entry(tt, xa, xb, xc, xd);
    lemma_nib_entry(tt, xa, xb, 0, 0);
    lemma_nib_entry(tt, xa, xb, xc, 0);
}

proof fn lemma_bit01(x: u64, j: u64)
    requires
        j < 64,
    ensures
        (x >> j) & 1u64 <= 1,
        sel(wbit(x, j), 1u64) == (x >> j) & 1u64,
        sel(wbit(x, j), 2u64) == ((x >> j) & 1u64) << 1u64,
        sel(wbit(x, j), 4u64) == ((x >> j) & 1u64) << 2u64,
        sel(wbit(x, j), 8u64) == ((x >> j) & 1u64) << 3u64,
{
    assert((x >> j) & 1u64 <= 1) by (bit_vector);
    let b = (x >> j) & 1u64;
    assert(b <= 1 ==> (if b == 1u64 { 2u64 } else { 0u64 }) == b << 1u64) by (bit_vector);
    assert(b <= 1 ==> (if b == 1u64 { 4u64 } else { 0u64 }) == b << 2u64) by (bit_vector);
    assert(b <= 1 ==> (if b == 1u64 { 8u64 } else { 0u64 }) == b << 3u64) by (bit_vector);
    assert(b <= 1 ==> (if b == 1u64 { 1u64 } else { 0u64 }) == b) by (bit_vector);
}

/// The gate's word: bit `j` is the gate function of bit `j` of the arguments.
fn gate_word(kind: u8, gm: &[u64; 16], x: u64, y: u64, z: u64, u: u64, Ghost(tt): Ghost<u64>) -> (r: u64)
    requires
        tt < 65536,
        kind == kind_of(tt),
        forall|i: int| 0 <= i < 16 ==> #[trigger] gm@[i] == plan_mask(tt, i),
    ensures
        forall|j: u64| j < 64 ==> #[trigger] wbit(r, j) == eval(tt, wbit(x, j), wbit(y, j), wbit(z, j), wbit(u, j)),
{
    proof {
        lemma_kind_nibbles(tt);
        assert forall|q: int| 0 <= q < 4 implies #[trigger] nib(tt, q) < 16 by {
            assert(tt & 15u64 < 16u64) by (bit_vector);
            assert((tt >> 4u64) & 15u64 < 16u64) by (bit_vector);
            assert((tt >> 8u64) & 15u64 < 16u64) by (bit_vector);
            assert((tt >> 12u64) & 15u64 < 16u64) by (bit_vector);
        }
        assert(gm@[0] == plan_mask(tt, 0));
        assert(gm@[1] == plan_mask(tt, 1));
        assert(gm@[2] == plan_mask(tt, 2));
        assert(gm@[3] == plan_mask(tt, 3));
    }
    let f0 = gm[0] ^ (gm[1] & x) ^ (gm[2] & y) ^ (gm[3] & (x & y));
    proof {
        assert forall|j: u64| j < 64 implies (#[trigger] (f0 >> j) & 1u64) == (nib(tt, 0) >> (((x >> j) & 1u64) | (((y
            >> j) & 1u64) << 1u64))) & 1u64 by {
            lemma_anf_bit(nib(tt, 0), gm@[0], gm@[1], gm@[2], gm@[3], x, y, j);
        }
    }
    if kind == 2 {
        proof {
            assert forall|j: u64| j < 64 implies #[trigger] wbit(f0, j) == eval(
                tt,
                wbit(x, j),
                wbit(y, j),
                wbit(z, j),
                wbit(u, j),
            ) by {
                lemma_bit01(x, j);
                lemma_bit01(y, j);
                lemma_bit01(z, j);
                lemma_bit01(u, j);
                lemma_nib_entry(tt, (x >> j) & 1u64, (y >> j) & 1u64, (z >> j) & 1u64, (u >> j) & 1u64);
            }
        }
        return f0;
    }
    proof {
        assert(gm@[4] == plan_mask(tt, 4));
        assert(gm@[5] == plan_mask(tt, 5));
        assert(gm@[6] == plan_mask(tt, 6));
        assert(gm@[7] == plan_mask(tt, 7));
    }
    let f1 = gm[4] ^ (gm[5] & x) ^ (gm[6] & y) ^ (gm[7] & (x & y));
    let g0 = f0 ^ (z & (f0 ^ f1));
    proof {
        assert forall|j: u64| j < 64 implies (#[trigger] (g0 >> j) & 1u64) == (nib(
            tt,
            ((z >> j) & 1u64) as int,
        ) >> (((x >> j) & 1u64) | (((y >> j) & 1u64) << 1u64))) & 1u64 by {
            lemma_anf_bit(nib(tt, 1), gm@[4], gm@[5], gm@[6], gm@[7], x, y, j);
            lemma_mux_bit(f0, f1, z, j);
            lemma_bit01(z, j);
        }
    }
    if kind == 3 {
        proof {
            assert forall|j: u64| j < 64 implies #[trigger] wbit(g0, j) == eval(
                tt,
                wbit(x, j),
                wbit(y, j),
                wbit(z, j),
                wbit(u, j),
            ) by {
                lemma_bit01(x, j);
                lemma_bit01(y, j);
                lemma_bit01(z, j);
                lemma_bit01(u, j);
                lemma_nib_entry(tt, (x >> j) & 1u64, (y >> j) & 1u64, (z >> j) & 1u64, (u >> j) & 1u64);
            }
        }
        return g0;
    }
    proof {
        assert(gm@[8] == plan_mask(tt, 8));
        assert(gm@[9] == plan_mask(tt, 9));
        assert(gm@[10] == plan_mask(tt, 10));
        assert(gm@[11] == plan_mask(tt, 11));
        assert(gm@[12] == plan_mask(tt, 12));
        assert(gm@[13] == plan_mask(tt, 13));
        assert(gm@[14] == plan_mask(tt, 14));
        assert(gm@[15] == plan_mask(tt, 15));
    }
    let f2 = gm[8] ^ (gm[9] & x) ^ (gm[10] & y) ^ (gm[11] & (x & y));
    let f3 = gm[12] ^ (gm[13] & x) ^ (gm[14] & y) ^ (gm[15] & (x & y));
    let g1 = f2 ^ (z & (f2 ^ f3));
    let r = g0 ^ (u & (g0 ^ g1));
    proof {
        assert forall|j: u64| j < 64 implies #[trigger] wbit(r, j) == eval(
            tt,
            wbit(x, j),
            wbit(y, j),
            wbit(z, j),
            wbit(u, j),
        ) by {
            lemma_anf_bit(nib(tt, 2), gm@[8], gm@[9], gm@[10], gm@[11], x, y, j);
            lemma_anf_bit(nib(tt, 3), gm@[12], gm@[13], gm@[14], gm@[15], x, y, j);
            lemma_mux_bit(f2, f3, z, j);
            lemma_mux_bit(g0, g1, u, j);
            lemma_bit01(x, j);
            lemma_bit01(y, j);
            lemma_bit01(z, j);
            lemma_bit01(u, j);
            assert((g0 >> j) & 1u64 == (nib(tt, ((z >> j) & 1u64) as int) >> (((x >> j) & 1u64) | (((y >> j) & 1u64)
                << 1u64))) & 1u64);
            lemma_nib_entry(tt, (x >> j) & 1u64, (y >> j) & 1u64, (z >> j) & 1u64, (u >> j) & 1u64);
        }
    }
    r
}

/// The plan of a table: its kind and its sixteen masks.
fn plan_masks(tt: u64, ms: &mut Vec<u64>)
    requires
        tt < 65536,
    ensures
        final(ms)@.len() == old(ms)@.len() + 16,
        forall|i: int| 0 <= i < old(ms)@.len() ==> #[trigger] final(ms)@[i] == old(ms)@[i],
        forall|i: int| 0 <= i < 16 ==> #[trigger] final(ms)@[old(ms)@.len() + i] == plan_mask(tt, i),
{
    let ghost start = ms@.len();
    let mut q: u64 = 0;
    while q < 4
        invariant
            q <= 4,
            start == old(ms)@.len(),
            ms@.len() == start + 4 * q,
            forall|i: int| 0 <= i < start ==> #[trigger] ms@[i] == old(ms)@[i],
            forall|i: int| 0 <= i < 4 * q ==> #[trigger] ms@[start + i] == plan_mask(tt, i),
        decreases 4 - q,
    {
        let t = (tt >> (4 * q)) & 15;
        proof {
            assert(t == nib(tt, q as int)) by {
                if q == 0 {
                    assert((tt >> (4u64 * 0u64)) & 15u64 == tt & 15u64) by (bit_vector);
                } else if q == 1 {
                    assert((tt >> (4u64 * 1u64)) & 15u64 == (tt >> 4u64) & 15u64) by (bit_vector);
                } else if q == 2 {
                    assert((tt >> (4u64 * 2u64)) & 15u64 == (tt >> 8u64) & 15u64) by (bit_vector);
                } else {
                    assert((tt >> (4u64 * 3u64)) & 15u64 == (tt >> 12u64) & 15u64) by (bit_vector);
                }
            }
        }
        let c0 = t & 1;
        let c1 = (t ^ (t >> 1)) & 1;
        let c2 = (t ^ (t >> 2)) & 1;
        let c3 = (t ^ (t >> 1) ^ (t >> 2) ^ (t >> 3)) & 1;
        ms.push(if c0 == 1 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
        ms.push(if c1 == 1 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
        ms.push(if c2 == 1 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
        ms.push(if c3 == 1 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 });
        proof {
            assert forall|i: int| 0 <= i < 4 * (q + 1) implies #[trigger] ms@[start + i] == plan_mask(tt, i) by {
                if i >= 4 * q {
                    assert(i / 4 == q as int);
                    assert(i % 4 == i - 4 * q);
                }
            }
        }
        q += 1;
    }
}

fn kind_exec(tt: u64) -> (k: u8)
    ensures
        k == kind_of(tt),
{
    if tt & 0xfff == (tt >> 4) & 0xfff {
        2
    } else if tt & 0xff == (tt >> 8) & 0xff {
        3
    } else {
        4
    }
}

// ---------------------------------------------------------------------------
// Constants

pub open spec fn abs_var(l: int) -> int {
    if l < 0 {
        -l
    } else {
        l
    }
}

/// What the constants say of a literal.
pub open spec fn lit_val(cv: Seq<Option<bool>>, l: int) -> Option<bool> {
    let v = abs_var(l);
    if 0 <= v < cv.len() {
        match cv[v] {
            Some(b) => Some(if l > 0 {
                b
            } else {
                !b
            }),
            None => None,
        }
    } else {
        None
    }
}

/// The table of constants records only values that `a` has.
pub open spec fn const_ok(a: Assignment, cv: Seq<Option<bool>>) -> bool {
    forall|v: int|
        0 <= v < cv.len() ==> ((#[trigger] cv[v]) == Some(true) ==> a(v as nat)) && (cv[v] == Some(false) ==> !a(
            v as nat,
        ))
}

proof fn lemma_lit_val_false(a: Assignment, cv: Seq<Option<bool>>, l: int)
    requires
        const_ok(a, cv),
        lit_val(cv, l) == Some(false),
    ensures
        !lit_true(a, l),
{
    let v = abs_var(l);
    assert(cv[v] == Some(true) || cv[v] == Some(false));
}

fn var_of(m: i32) -> (v: usize)
    ensures
        v as int == abs_var(m as int),
{
    if m >= 0 {
        m as usize
    } else {
        (-(m as i64)) as usize
    }
}

fn lit_val_exec(cv: &Vec<Option<bool>>, m: i32) -> (r: Option<bool>)
    ensures
        r == lit_val(cv@, m as int),
{
    let v = var_of(m);
    if v < cv.len() {
        match cv[v] {
            Some(b) => Some(if m > 0 {
                b
            } else {
                !b
            }),
            None => None,
        }
    } else {
        None
    }
}

/// Each constant is forced by its clause: every other literal of the clause
/// is false by the constants before it.
fn check_consts(f: &[Vec<i32>], cv: &mut Vec<Option<bool>>, consts: &Vec<Const>) -> (ok: bool)
    requires
        forall|a: Assignment| satisfies(a, cnf_view(f@)) ==> #[trigger] const_ok(a, cv@),
    ensures
        final(cv)@.len() == old(cv)@.len(),
        ok ==> forall|a: Assignment| satisfies(a, cnf_view(f@)) ==> #[trigger] const_ok(a, final(cv)@),
{
    let mut i: usize = 0;
    while i < consts.len()
        invariant
            i <= consts.len(),
            cv@.len() == old(cv)@.len(),
            forall|a: Assignment| satisfies(a, cnf_view(f@)) ==> #[trigger] const_ok(a, cv@),
        decreases consts.len() - i,
    {
        let l = consts[i].lit;
        let ci = consts[i].clause;
        if l == 0 || ci == 0 || ci > f.len() {
            return false;
        }
        let v = var_of(l);
        if v >= cv.len() {
            return false;
        }
        let c = &f[ci - 1];
        let mut k: usize = 0;
        while k < c.len()
            invariant
                k <= c.len(),
                1 <= ci <= f.len(),
                c@ == f@[ci - 1]@,
                cv@.len() == old(cv)@.len(),
                forall|q: int|
                    0 <= q < k ==> (#[trigger] c@[q]) == l || lit_val(cv@, c@[q] as int) == Some(false),
            decreases c.len() - k,
        {
            let m = c[k];
            if m != l {
                match lit_val_exec(cv, m) {
                    Some(false) => {},
                    _ => {
                        return false;
                    },
                }
            }
            k += 1;
        }
        let ghost cv0 = cv@;
        cv.set(v, Some(l > 0));
        proof {
            assert forall|a: Assignment| satisfies(a, cnf_view(f@)) implies #[trigger] const_ok(a, cv@) by {
                assert(const_ok(a, cv0));
                let q = lemma_model_clause(a, f@, ci - 1);
                if c@[q] != l {
                    lemma_lit_val_false(a, cv0, c@[q] as int);
                }
                assert(lit_true(a, l as int));
                assert forall|w: int| 0 <= w < cv@.len() implies ((#[trigger] cv@[w]) == Some(true) ==> a(w as nat)) && (
                cv@[w] == Some(false) ==> !a(w as nat)) by {
                    if w != v as int {
                        assert(cv@[w] == cv0[w]);
                    }
                }
            }
        }
        i += 1;
    }
    true
}

// ---------------------------------------------------------------------------
// Gates

/// `a` gives the arguments the values of `combo`'s bits.
pub open spec fn matches_combo(a: Assignment, g: Gate, combo: u64) -> bool {
    &&& a(g.a as nat) == (combo & 1u64 == 1u64)
    &&& a(g.b as nat) == ((combo >> 1u64) & 1u64 == 1u64)
    &&& a(g.c as nat) == ((combo >> 2u64) & 1u64 == 1u64)
    &&& a(g.d as nat) == ((combo >> 3u64) & 1u64 == 1u64)
}

pub open spec fn gate_holds(a: Assignment, g: Gate) -> bool {
    a(g.out as nat) == eval(g.tt, a(g.a as nat), a(g.b as nat), a(g.c as nat), a(g.d as nat))
}

/// Every model computes the gate.
pub open spec fn gate_ok(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, g: Gate) -> bool {
    forall|a: Assignment| satisfies(a, cnf_view(f)) && const_ok(a, cv) ==> #[trigger] gate_holds(a, g)
}

/// Literal `m` is false when the arguments have `combo`'s values and the
/// constants hold.
fn lit_false_exec(cv: &Vec<Option<bool>>, g: &Gate, combo: u64, m: i32) -> (r: bool)
    ensures
        r ==> forall|a: Assignment|
            const_ok(a, cv@) && matches_combo(a, *g, combo) ==> !#[trigger] lit_true(a, m as int),
{
    let v = var_of(m);
    let pos = m > 0;
    if v == g.a {
        pos != (combo & 1 == 1)
    } else if v == g.b {
        pos != ((combo >> 1) & 1 == 1)
    } else if v == g.c {
        pos != ((combo >> 2) & 1 == 1)
    } else if v == g.d {
        pos != ((combo >> 3) & 1 == 1)
    } else {
        match lit_val_exec(cv, m) {
            Some(false) => {
                proof {
                    assert forall|a: Assignment|
                        const_ok(a, cv@) && matches_combo(a, *g, combo) implies !#[trigger] lit_true(a, m as int) by {
                        lemma_lit_val_false(a, cv@, m as int);
                    }
                }
                true
            },
            _ => false,
        }
    }
}

/// Clause `c` forces `g.out` to `want` under `combo`: every literal of `c` is
/// the output literal with that polarity, or is false.
fn forces_exec(cv: &Vec<Option<bool>>, g: &Gate, combo: u64, want: bool, c: &Vec<i32>) -> (r: bool)
    ensures
        r ==> forall|a: Assignment, k: int|
            const_ok(a, cv@) && matches_combo(a, *g, combo) && 0 <= k < c@.len() && #[trigger] lit_true(
                a,
                c@[k] as int,
            ) ==> a(g.out as nat) == want,
{
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c.len(),
            forall|a: Assignment, q: int|
                const_ok(a, cv@) && matches_combo(a, *g, combo) && 0 <= q < k && #[trigger] lit_true(a, c@[q] as int)
                    ==> a(g.out as nat) == want,
        decreases c.len() - k,
    {
        let m = c[k];
        if var_of(m) == g.out && (m > 0) == want {
        } else if lit_false_exec(cv, g, combo, m) {
        } else {
            return false;
        }
        k += 1;
    }
    true
}

proof fn lemma_combo_bits(va: bool, vb: bool, vc: bool, vd: bool)
    ensures
        idx4(va, vb, vc, vd) < 16,
        (idx4(va, vb, vc, vd) & 1u64 == 1u64) == va,
        ((idx4(va, vb, vc, vd) >> 1u64) & 1u64 == 1u64) == vb,
        ((idx4(va, vb, vc, vd) >> 2u64) & 1u64 == 1u64) == vc,
        ((idx4(va, vb, vc, vd) >> 3u64) & 1u64 == 1u64) == vd,
{
    let x = idx4(va, vb, vc, vd);
    let sa = sel(va, 1u64);
    let sb = sel(vb, 2u64);
    let sc = sel(vc, 4u64);
    let sd = sel(vd, 8u64);
    assert(x == sa | sb | sc | sd);
    assert((sa == 0u64 || sa == 1u64) && (sb == 0u64 || sb == 2u64) && (sc == 0u64 || sc == 4u64) && (sd == 0u64 || sd
        == 8u64));
    assert(((sa == 0u64 || sa == 1u64) && (sb == 0u64 || sb == 2u64) && (sc == 0u64 || sc == 4u64) && (sd == 0u64
        || sd == 8u64)) ==> ((sa | sb | sc | sd) < 16u64 && (((sa | sb | sc | sd) & 1u64 == 1u64) == (sa == 1u64)) && ((((
    sa | sb | sc | sd) >> 1u64) & 1u64 == 1u64) == (sb == 2u64)) && ((((sa | sb | sc | sd) >> 2u64) & 1u64 == 1u64)
        == (sc == 4u64)) && ((((sa | sb | sc | sd) >> 3u64) & 1u64 == 1u64) == (sd == 8u64)))) by (bit_vector);
}

/// Under each of the sixteen assignments of the arguments, one of the gate's
/// clauses forces its output to the gate function's value.
fn gate_ok_exec(f: &[Vec<i32>], cv: &Vec<Option<bool>>, g: &Gate) -> (r: bool)
    ensures
        r ==> gate_ok(f@, cv@, *g),
{
    let mut combo: u64 = 0;
    while combo < 16
        invariant
            combo <= 16,
            forall|cb: u64, a: Assignment|
                cb < combo && satisfies(a, cnf_view(f@)) && const_ok(a, cv@) && #[trigger] matches_combo(a, *g, cb)
                    ==> a(g.out as nat) == ((g.tt >> cb) & 1u64 == 1u64),
        decreases 16 - combo,
    {
        let want = (g.tt >> combo) & 1 == 1;
        let mut q: usize = 0;
        let mut found = false;
        while q < g.clauses.len()
            invariant
                q <= g.clauses.len(),
                want == ((g.tt >> combo) & 1u64 == 1u64),
                found ==> forall|a: Assignment|
                    satisfies(a, cnf_view(f@)) && const_ok(a, cv@) && #[trigger] matches_combo(a, *g, combo) ==> a(
                        g.out as nat,
                    ) == want,
            decreases g.clauses.len() - q,
        {
            let ci = g.clauses[q];
            if ci >= 1 && ci <= f.len() && forces_exec(cv, g, combo, want, &f[ci - 1]) {
                proof {
                    assert forall|a: Assignment|
                        satisfies(a, cnf_view(f@)) && const_ok(a, cv@) && #[trigger] matches_combo(
                            a,
                            *g,
                            combo,
                        ) implies a(g.out as nat) == want by {
                        let k = lemma_model_clause(a, f@, ci - 1);
                    }
                }
                found = true;
                break;
            }
            q += 1;
        }
        if !found {
            return false;
        }
        combo += 1;
    }
    proof {
        assert forall|a: Assignment| satisfies(a, cnf_view(f@)) && const_ok(a, cv@) implies #[trigger] gate_holds(
            a,
            *g,
        ) by {
            let cb = idx4(a(g.a as nat), a(g.b as nat), a(g.c as nat), a(g.d as nat));
            lemma_combo_bits(a(g.a as nat), a(g.b as nat), a(g.c as nat), a(g.d as nat));
            assert(matches_combo(a, *g, cb));
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Marks: the variables that have a value at each point

pub open spec fn marks0(cv: Seq<Option<bool>>) -> Seq<bool> {
    cv.map_values(|o: Option<bool>| o != None::<bool>)
}

pub open spec fn marks_inputs(m: Seq<bool>, inputs: Seq<usize>, k: nat) -> Seq<bool>
    decreases k,
{
    if k == 0 || k > inputs.len() {
        m
    } else {
        let m1 = marks_inputs(m, inputs, (k - 1) as nat);
        if (inputs[k - 1] as int) < m1.len() {
            m1.update(inputs[k - 1] as int, true)
        } else {
            m1
        }
    }
}

pub open spec fn marks_gates(m: Seq<bool>, gates: Seq<Gate>, i: nat) -> Seq<bool>
    decreases i,
{
    if i == 0 || i > gates.len() {
        m
    } else {
        let m1 = marks_gates(m, gates, (i - 1) as nat);
        if (gates[i - 1].out as int) < m1.len() {
            m1.update(gates[i - 1].out as int, true)
        } else {
            m1
        }
    }
}

pub open spec fn marked(m: Seq<bool>, v: usize) -> bool {
    (v as int) < m.len() && m[v as int]
}

/// The gate reads only marked variables and writes inside the table.
pub open spec fn gate_step_ok(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, m: Seq<bool>, g: Gate) -> bool {
    &&& marked(m, g.a)
    &&& marked(m, g.b)
    &&& marked(m, g.c)
    &&& marked(m, g.d)
    &&& (g.out as int) < m.len()
    &&& g.tt < 65536
    &&& gate_ok(f, cv, g)
}

proof fn lemma_marks_inputs_len(m: Seq<bool>, inputs: Seq<usize>, k: nat)
    ensures
        marks_inputs(m, inputs, k).len() == m.len(),
    decreases k,
{
    if k > 0 && k <= inputs.len() {
        lemma_marks_inputs_len(m, inputs, (k - 1) as nat);
    }
}

proof fn lemma_marks_gates_len(m: Seq<bool>, gates: Seq<Gate>, i: nat)
    ensures
        marks_gates(m, gates, i).len() == m.len(),
    decreases i,
{
    if i > 0 && i <= gates.len() {
        lemma_marks_gates_len(m, gates, (i - 1) as nat);
    }
}

fn mark_inputs(d: &mut Vec<bool>, inputs: &Vec<usize>) -> (ok: bool)
    ensures
        final(d)@.len() == old(d)@.len(),
        ok ==> final(d)@ == marks_inputs(old(d)@, inputs@, inputs.len() as nat),
        ok ==> forall|k: int| 0 <= k < inputs.len() ==> (#[trigger] inputs@[k] as int) < old(d)@.len(),
{
    let mut k: usize = 0;
    while k < inputs.len()
        invariant
            k <= inputs.len(),
            d@.len() == old(d)@.len(),
            d@ == marks_inputs(old(d)@, inputs@, k as nat),
            forall|q: int| 0 <= q < k ==> (#[trigger] inputs@[q] as int) < old(d)@.len(),
        decreases inputs.len() - k,
    {
        let v = inputs[k];
        if v >= d.len() {
            return false;
        }
        proof {
            lemma_marks_inputs_len(old(d)@, inputs@, k as nat);
        }
        d.set(v, true);
        k += 1;
    }
    true
}

fn is_marked(d: &Vec<bool>, v: usize) -> (r: bool)
    ensures
        r == marked(d@, v),
{
    v < d.len() && d[v]
}

/// The gates are justified and read only variables that have a value by then.
fn check_gates(f: &[Vec<i32>], cv: &Vec<Option<bool>>, d: &mut Vec<bool>, gates: &Vec<Gate>) -> (ok: bool)
    ensures
        final(d)@.len() == old(d)@.len(),
        ok ==> final(d)@ == marks_gates(old(d)@, gates@, gates.len() as nat),
        ok ==> forall|i: int|
            0 <= i < gates.len() ==> #[trigger] gate_step_ok(f@, cv@, marks_gates(old(d)@, gates@, i as nat), gates@[i]),
{
    let mut i: usize = 0;
    while i < gates.len()
        invariant
            i <= gates.len(),
            d@.len() == old(d)@.len(),
            d@ == marks_gates(old(d)@, gates@, i as nat),
            forall|q: int|
                0 <= q < i ==> #[trigger] gate_step_ok(f@, cv@, marks_gates(old(d)@, gates@, q as nat), gates@[q]),
        decreases gates.len() - i,
    {
        let g = &gates[i];
        if !is_marked(d, g.a) || !is_marked(d, g.b) || !is_marked(d, g.c) || !is_marked(d, g.d) || g.out >= d.len()
            || g.tt >= 65536 {
            return false;
        }
        if !gate_ok_exec(f, cv, g) {
            return false;
        }
        proof {
            lemma_marks_gates_len(old(d)@, gates@, i as nat);
        }
        d.set(g.out, true);
        i += 1;
    }
    true
}

/// Every literal of the clause is on a marked variable.
pub open spec fn lits_marked(m: Seq<bool>, c: Seq<i32>) -> bool {
    forall|k: int|
        0 <= k < c.len() ==> (#[trigger] c[k]) != 0 && abs_var(c[k] as int) < m.len() && m[abs_var(c[k] as int)]
}

pub open spec fn tests_ok(f: Seq<Vec<i32>>, m: Seq<bool>, tests: Seq<usize>) -> bool {
    forall|q: int|
        0 <= q < tests.len() ==> 1 <= #[trigger] tests[q] <= f.len() && lits_marked(m, f[tests[q] - 1]@)
}

fn check_tests(f: &[Vec<i32>], d: &Vec<bool>, tests: &Vec<usize>) -> (ok: bool)
    ensures
        ok ==> tests_ok(f@, d@, tests@),
{
    let mut q: usize = 0;
    while q < tests.len()
        invariant
            q <= tests.len(),
            forall|p: int|
                0 <= p < q ==> 1 <= #[trigger] tests@[p] <= f.len() && lits_marked(d@, f@[tests@[p] - 1]@),
        decreases tests.len() - q,
    {
        let ci = tests[q];
        if ci == 0 || ci > f.len() {
            return false;
        }
        let c = &f[ci - 1];
        let mut k: usize = 0;
        while k < c.len()
            invariant
                k <= c.len(),
                c@ == f@[ci - 1]@,
                forall|p: int|
                    0 <= p < k ==> (#[trigger] c@[p]) != 0 && abs_var(c@[p] as int) < d@.len() && d@[abs_var(
                        c@[p] as int,
                    )],
            decreases c.len() - k,
        {
            let m = c[k];
            if m == 0 || !is_marked(d, var_of(m)) {
                return false;
            }
            k += 1;
        }
        q += 1;
    }
    true
}

// ---------------------------------------------------------------------------
// The simulation, one pattern at a time

/// Bit `k` of a natural number.
pub open spec fn bit(x: nat, k: nat) -> bool
    decreases k,
{
    if k == 0 {
        x % 2 == 1
    } else {
        bit(x / 2, (k - 1) as nat)
    }
}

pub open spec fn base_vals(cv: Seq<Option<bool>>) -> Seq<bool> {
    cv.map_values(|o: Option<bool>| o == Some(true))
}

/// Input `k` takes bit `k` of the pattern.
pub open spec fn set_inputs(vals: Seq<bool>, inputs: Seq<usize>, pat: nat, k: nat) -> Seq<bool>
    decreases k,
{
    if k == 0 || k > inputs.len() {
        vals
    } else {
        let v1 = set_inputs(vals, inputs, pat, (k - 1) as nat);
        if (inputs[k - 1] as int) < v1.len() {
            v1.update(inputs[k - 1] as int, bit(pat, (k - 1) as nat))
        } else {
            v1
        }
    }
}

pub open spec fn getv(vals: Seq<bool>, x: usize) -> bool {
    if (x as int) < vals.len() {
        vals[x as int]
    } else {
        false
    }
}

pub open spec fn run_gates(vals: Seq<bool>, gates: Seq<Gate>, i: nat) -> Seq<bool>
    decreases i,
{
    if i == 0 || i > gates.len() {
        vals
    } else {
        let v1 = run_gates(vals, gates, (i - 1) as nat);
        let g = gates[i - 1];
        if (g.out as int) < v1.len() {
            v1.update(g.out as int, eval(g.tt, getv(v1, g.a), getv(v1, g.b), getv(v1, g.c), getv(v1, g.d)))
        } else {
            v1
        }
    }
}

/// The values of the variables under input pattern `pat`.
pub open spec fn sim(cv: Seq<Option<bool>>, inputs: Seq<usize>, gates: Seq<Gate>, pat: nat) -> Seq<bool> {
    run_gates(set_inputs(base_vals(cv), inputs, pat, inputs.len() as nat), gates, gates.len() as nat)
}

pub open spec fn lit_false_in(vals: Seq<bool>, m: int) -> bool {
    &&& m != 0
    &&& abs_var(m) < vals.len()
    &&& if m > 0 {
        !vals[m]
    } else {
        vals[-m]
    }
}

pub open spec fn clause_false_in(vals: Seq<bool>, c: Seq<i32>) -> bool {
    forall|k: int| 0 <= k < c.len() ==> #[trigger] lit_false_in(vals, c[k] as int)
}

/// Some test clause is false under pattern `pat`.
pub open spec fn covered(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert, pat: nat) -> bool {
    exists|q: int|
        0 <= q < c.tests.len() && 1 <= c.tests[q] <= f.len() && #[trigger] clause_false_in(
            sim(cv, c.inputs@, c.gates@, pat),
            f[c.tests[q] - 1]@,
        )
}

proof fn lemma_set_inputs_len(vals: Seq<bool>, inputs: Seq<usize>, pat: nat, k: nat)
    ensures
        set_inputs(vals, inputs, pat, k).len() == vals.len(),
    decreases k,
{
    if k > 0 && k <= inputs.len() {
        lemma_set_inputs_len(vals, inputs, pat, (k - 1) as nat);
    }
}

proof fn lemma_run_gates_len(vals: Seq<bool>, gates: Seq<Gate>, i: nat)
    ensures
        run_gates(vals, gates, i).len() == vals.len(),
    decreases i,
{
    if i > 0 && i <= gates.len() {
        lemma_run_gates_len(vals, gates, (i - 1) as nat);
    }
}

// ---------------------------------------------------------------------------
// Patterns and bits

proof fn lemma_bit_split(q: nat, r: nat, m: nat, k: nat)
    requires
        r < pow2(m),
    ensures
        bit(q * pow2(m) + r, k) == if k < m {
            bit(r, k)
        } else {
            bit(q, (k - m) as nat)
        },
    decreases m,
{
    lemma2_to64();
    if m == 0 {
        assert(r == 0);
        assert(q * 1 + 0 == q);
    } else {
        let x = q * pow2(m) + r;
        let h = q * pow2((m - 1) as nat);
        lemma_pow2_unfold(m);
        assert(q * pow2(m) == 2 * h) by (nonlinear_arith)
            requires
                pow2(m) == 2 * pow2((m - 1) as nat),
                h == q * pow2((m - 1) as nat),
        ;
        assert(x == 2 * h + r);
        assert(x / 2 == h + r / 2 && x % 2 == r % 2) by {
            lemma_fundamental_div_mod(r as int, 2);
            lemma_fundamental_div_mod_converse(x as int, 2, (h + r / 2) as int, (r % 2) as int);
        }
        assert(r / 2 < pow2((m - 1) as nat));
        if k == 0 {
        } else {
            lemma_bit_split(q, r / 2, (m - 1) as nat, (k - 1) as nat);
            assert(x / 2 == q * pow2((m - 1) as nat) + r / 2);
        }
    }
}

/// Machine bits are bits.
proof fn lemma_wbit_is_bit(x: u64, s: u64)
    requires
        s < 64,
    ensures
        wbit(x, s) == bit(x as nat, s as nat),
    decreases s,
{
    if s == 0 {
        assert((x >> 0u64) & 1u64 == x % 2) by (bit_vector);
    } else {
        lemma_wbit_is_bit(x >> 1u64, (s - 1) as u64);
        assert((x >> s) == ((x >> 1u64) >> ((s - 1) as u64))) by (bit_vector)
            requires
                0 < s < 64,
        ;
        assert(x >> 1u64 == x / 2) by (bit_vector);
    }
}

pub open spec fn word_pat(w: u64, j: u64) -> nat {
    (w as nat) * 64 + (j as nat)
}

proof fn lemma_pow2_6()
    ensures
        pow2(6) == 64,
{
    lemma2_to64();
}

/// The low six input words.
pub open spec fn low_word(k: int) -> u64 {
    if k == 0 {
        0xaaaa_aaaa_aaaa_aaaau64
    } else if k == 1 {
        0xcccc_cccc_cccc_ccccu64
    } else if k == 2 {
        0xf0f0_f0f0_f0f0_f0f0u64
    } else if k == 3 {
        0xff00_ff00_ff00_ff00u64
    } else if k == 4 {
        0xffff_0000_ffff_0000u64
    } else {
        0xffff_ffff_0000_0000u64
    }
}

proof fn lemma_low_word(k: u64, j: u64)
    requires
        k < 6,
        j < 64,
    ensures
        wbit(low_word(k as int), j) == ((j >> k) & 1u64 == 1u64),
{
    if k == 0 {
        assert(((0xaaaa_aaaa_aaaa_aaaau64 >> j) & 1u64 == 1u64) == ((j >> 0u64) & 1u64 == 1u64)) by (bit_vector)
            requires
                j < 64,
        ;
    } else if k == 1 {
        assert(((0xcccc_cccc_cccc_ccccu64 >> j) & 1u64 == 1u64) == ((j >> 1u64) & 1u64 == 1u64)) by (bit_vector)
            requires
                j < 64,
        ;
    } else if k == 2 {
        assert(((0xf0f0_f0f0_f0f0_f0f0u64 >> j) & 1u64 == 1u64) == ((j >> 2u64) & 1u64 == 1u64)) by (bit_vector)
            requires
                j < 64,
        ;
    } else if k == 3 {
        assert(((0xff00_ff00_ff00_ff00u64 >> j) & 1u64 == 1u64) == ((j >> 3u64) & 1u64 == 1u64)) by (bit_vector)
            requires
                j < 64,
        ;
    } else if k == 4 {
        assert(((0xffff_0000_ffff_0000u64 >> j) & 1u64 == 1u64) == ((j >> 4u64) & 1u64 == 1u64)) by (bit_vector)
            requires
                j < 64,
        ;
    } else {
        assert(((0xffff_ffff_0000_0000u64 >> j) & 1u64 == 1u64) == ((j >> 5u64) & 1u64 == 1u64)) by (bit_vector)
            requires
                j < 64,
        ;
    }
}

proof fn lemma_full_words(j: u64)
    requires
        j < 64,
    ensures
        wbit(0xffff_ffff_ffff_ffffu64, j),
        !wbit(0u64, j),
{
    assert(((0xffff_ffff_ffff_ffffu64 >> j) & 1u64 == 1u64)) by (bit_vector)
        requires
            j < 64,
    ;
    assert(!((0u64 >> j) & 1u64 == 1u64)) by (bit_vector);
}

/// The word of input `k` in word `w` of the sweep.
fn input_word(k: u64, w: u64) -> (r: u64)
    requires
        k < 64 + 6,
    ensures
        forall|j: u64| j < 64 ==> #[trigger] wbit(r, j) == bit(word_pat(w, j), k as nat),
{
    if k < 6 {
        let r = if k == 0 {
            0xaaaa_aaaa_aaaa_aaaau64
        } else if k == 1 {
            0xcccc_cccc_cccc_ccccu64
        } else if k == 2 {
            0xf0f0_f0f0_f0f0_f0f0u64
        } else if k == 3 {
            0xff00_ff00_ff00_ff00u64
        } else if k == 4 {
            0xffff_0000_ffff_0000u64
        } else {
            0xffff_ffff_0000_0000u64
        };
        proof {
            assert(r == low_word(k as int));
            assert forall|j: u64| j < 64 implies #[trigger] wbit(r, j) == bit(word_pat(w, j), k as nat) by {
                lemma_low_word(k, j);
                lemma_wbit_is_bit(j, k);
                lemma_pow2_6();
                lemma_bit_split(w as nat, j as nat, 6, k as nat);
            }
        }
        r
    } else {
        let s = k - 6;
        let r = if (w >> s) & 1 == 1 {
            0xffff_ffff_ffff_ffffu64
        } else {
            0u64
        };
        proof {
            assert forall|j: u64| j < 64 implies #[trigger] wbit(r, j) == bit(word_pat(w, j), k as nat) by {
                lemma_full_words(j);
                lemma_wbit_is_bit(w, s);
                lemma_pow2_6();
                lemma_bit_split(w as nat, j as nat, 6, k as nat);
            }
        }
        r
    }
}

// ---------------------------------------------------------------------------
// The sweep

pub open spec fn base_word(o: Option<bool>) -> u64 {
    if o == Some(true) {
        0xffff_ffff_ffff_ffffu64
    } else {
        0u64
    }
}

/// Word `t` of variable `x`, in blocks of `wn` words a variable.
pub open spec fn at(s: Seq<u64>, wn: nat, x: int, t: int) -> u64 {
    s[x * wn + t]
}

/// Bit `j` of word `t` of every variable: a valuation.
pub open spec fn vals_at(s: Seq<u64>, wn: nat, nv1: nat, t: int, j: u64) -> Seq<bool> {
    Seq::new(nv1, |x: int| wbit(at(s, wn, x, t), j))
}

/// The number of word `t` of block `bi` in the sweep.
pub open spec fn wnum(bi: u64, wn: nat, t: int) -> u64 {
    ((bi as nat) * wn + t) as u64
}

proof fn lemma_idx(nv1: nat, wn: nat, x: int, t: int)
    requires
        0 <= x < nv1,
        0 <= t < wn,
    ensures
        0 <= x * wn + t < nv1 * wn,
        x * wn <= x * wn + t,
{
    assert(0 <= x * wn + t < nv1 * wn) by (nonlinear_arith)
        requires
            0 <= x < nv1,
            0 <= t < wn,
    ;
}

proof fn lemma_idx_inj(wn: nat, x: int, t: int, y: int, u: int)
    requires
        0 <= x,
        0 <= y,
        0 <= t < wn,
        0 <= u < wn,
    ensures
        (x * wn + t == y * wn + u) == (x == y && t == u),
{
    if x * wn + t == y * wn + u {
        lemma_fundamental_div_mod_converse(x * wn + t, wn as int, x, t);
        lemma_fundamental_div_mod_converse(y * wn + u, wn as int, y, u);
    }
}

proof fn lemma_at_set(s: Seq<u64>, wn: nat, nv1: nat, x0: int, t0: int, r: u64, x: int, t: int)
    requires
        s.len() == nv1 * wn,
        0 <= x0 < nv1,
        0 <= t0 < wn,
        0 <= x < nv1,
        0 <= t < wn,
    ensures
        at(s.update(x0 * wn + t0, r), wn, x, t) == if x == x0 && t == t0 {
            r
        } else {
            at(s, wn, x, t)
        },
{
    lemma_idx(nv1, wn, x0, t0);
    lemma_idx(nv1, wn, x, t);
    lemma_idx_inj(wn, x, t, x0, t0);
}

proof fn lemma_and_or_not(x: u64, y: u64, j: u64)
    requires
        j < 64,
    ensures
        wbit(x & y, j) == (wbit(x, j) && wbit(y, j)),
        wbit(x | y, j) == (wbit(x, j) || wbit(y, j)),
        wbit(!x, j) == !wbit(x, j),
{
    assert((((x & y) >> j) & 1u64 == 1u64) == (((x >> j) & 1u64 == 1u64) && ((y >> j) & 1u64 == 1u64))) by (bit_vector)
        requires
            j < 64,
    ;
    assert((((x | y) >> j) & 1u64 == 1u64) == (((x >> j) & 1u64 == 1u64) || ((y >> j) & 1u64 == 1u64))) by (bit_vector)
        requires
            j < 64,
    ;
    assert((((!x) >> j) & 1u64 == 1u64) == !((x >> j) & 1u64 == 1u64)) by (bit_vector)
        requires
            j < 64,
    ;
}

/// The patterns of word `t` of the block under which some test clause is false.
#[allow(unused_variables)] // parameters and bindings the proofs read; erased in a cargo build
fn any_false_at(f: &[Vec<i32>], tests: &Vec<usize>, s: &Vec<u64>, wn: usize, nv1: usize, t: usize) -> (af: u64)
    requires
        s@.len() == nv1 * wn,
        t < wn,
        forall|q: int|
            #![trigger tests@[q]]
            0 <= q < tests.len() ==> 1 <= tests@[q] <= f.len() && forall|k: int|
                0 <= k < f@[tests@[q] - 1]@.len() ==> (#[trigger] f@[tests@[q] - 1]@[k]) != 0 && abs_var(
                    f@[tests@[q] - 1]@[k] as int,
                ) < nv1,
    ensures
        forall|j: u64|
            j < 64 && #[trigger] wbit(af, j) ==> exists|q: int|
                0 <= q < tests.len() && #[trigger] clause_false_in(
                    vals_at(s@, wn as nat, nv1 as nat, t as int, j),
                    f@[tests@[q] - 1]@,
                ),
{
    let ghost vals = |j: u64| vals_at(s@, wn as nat, nv1 as nat, t as int, j);
    let mut af: u64 = 0;
    let mut q: usize = 0;
    proof {
        assert forall|j: u64| j < 64 && #[trigger] wbit(af, j) implies exists|p: int|
            0 <= p < q && #[trigger] clause_false_in(vals(j), f@[tests@[p] - 1]@) by {
            lemma_full_words(j);
        }
    }
    while q < tests.len()
        invariant
            q <= tests.len(),
            s@.len() == nv1 * wn,
            t < wn,
            vals == |j: u64| vals_at(s@, wn as nat, nv1 as nat, t as int, j),
            forall|qq: int|
                #![trigger tests@[qq]]
                0 <= qq < tests.len() ==> 1 <= tests@[qq] <= f.len() && forall|k: int|
                    0 <= k < f@[tests@[qq] - 1]@.len() ==> (#[trigger] f@[tests@[qq] - 1]@[k]) != 0 && abs_var(
                        f@[tests@[qq] - 1]@[k] as int,
                    ) < nv1,
            forall|j: u64|
                j < 64 && #[trigger] wbit(af, j) ==> exists|p: int|
                    0 <= p < q && #[trigger] clause_false_in(vals(j), f@[tests@[p] - 1]@),
        decreases tests.len() - q,
    {
        let ci = tests[q];
        let c = &f[ci - 1];
        let mut fm: u64 = 0xffff_ffff_ffff_ffffu64;
        let mut k: usize = 0;
        while k < c.len()
            invariant
                k <= c.len(),
                1 <= ci <= f.len(),
                c@ == f@[ci - 1]@,
                s@.len() == nv1 * wn,
                t < wn,
                vals == |j: u64| vals_at(s@, wn as nat, nv1 as nat, t as int, j),
                forall|kk: int| 0 <= kk < c@.len() ==> (#[trigger] c@[kk]) != 0 && abs_var(c@[kk] as int) < nv1,
                forall|j: u64|
                    j < 64 && #[trigger] wbit(fm, j) ==> forall|p: int|
                        0 <= p < k ==> #[trigger] lit_false_in(vals(j), c@[p] as int),
            decreases c.len() - k,
        {
            let m = c[k];
            let x = var_of(m);
            let slen = s.len();
            proof {
                lemma_idx(nv1 as nat, wn as nat, x as int, t as int);
            }
            let wv = s[x * wn + t];
            let lw = if m > 0 {
                !wv
            } else {
                wv
            };
            let fm2 = fm & lw;
            proof {
                assert forall|j: u64| j < 64 && #[trigger] wbit(fm2, j) implies forall|p: int|
                    0 <= p < k + 1 ==> #[trigger] lit_false_in(vals(j), c@[p] as int) by {
                    lemma_and_or_not(fm, lw, j);
                    lemma_and_or_not(wv, wv, j);
                    assert(vals(j)[x as int] == wbit(wv, j));
                    assert(lit_false_in(vals(j), c@[k as int] as int));
                }
            }
            fm = fm2;
            k += 1;
        }
        let af2 = af | fm;
        proof {
            assert forall|j: u64| j < 64 && #[trigger] wbit(af2, j) implies exists|p: int|
                0 <= p < q + 1 && #[trigger] clause_false_in(vals(j), f@[tests@[p] - 1]@) by {
                lemma_and_or_not(af, fm, j);
                if !wbit(af, j) {
                    assert(clause_false_in(vals(j), f@[tests@[q as int] - 1]@));
                }
            }
        }
        af = af2;
        q += 1;
    }
    af
}

/// What the earlier stages establish, as the sweep needs it.
pub open spec fn sweep_pre(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert) -> bool {
    &&& forall|k: int| #![trigger c.inputs@[k]] 0 <= k < c.inputs.len() ==> (c.inputs@[k] as int) < cv.len()
    &&& forall|i: int|
        #![trigger c.gates@[i]]
        0 <= i < c.gates.len() ==> (c.gates@[i].out as int) < cv.len() && (c.gates@[i].a as int) < cv.len() && (
        c.gates@[i].b as int) < cv.len() && (c.gates@[i].c as int) < cv.len() && (c.gates@[i].d as int) < cv.len()
            && c.gates@[i].tt < 65536
    &&& forall|q: int|
        #![trigger c.tests@[q]]
        0 <= q < c.tests.len() ==> 1 <= c.tests@[q] <= f.len() && forall|k: int|
            0 <= k < f[c.tests@[q] - 1]@.len() ==> (#[trigger] f[c.tests@[q] - 1]@[k]) != 0 && abs_var(
                f[c.tests@[q] - 1]@[k] as int,
            ) < cv.len()
}

/// The state of the simulation after the inputs `k`.
pub open spec fn st_inputs(cv: Seq<Option<bool>>, inputs: Seq<usize>, w: u64, j: u64, k: nat) -> Seq<bool> {
    set_inputs(base_vals(cv), inputs, word_pat(w, j), k)
}

/// The state of the simulation before gate `i`.
pub open spec fn st_gates(cv: Seq<Option<bool>>, inputs: Seq<usize>, gates: Seq<Gate>, w: u64, j: u64, i: nat) -> Seq<
    bool,
> {
    run_gates(set_inputs(base_vals(cv), inputs, word_pat(w, j), inputs.len() as nat), gates, i)
}

/// The variables the sweep writes: the inputs, then the gate outputs.
pub open spec fn dirty_ok(dirty: Seq<usize>, c: Cert, nv1: nat) -> bool {
    &&& dirty.len() == c.inputs.len() + c.gates.len()
    &&& forall|q: int| 0 <= q < dirty.len() ==> (#[trigger] dirty[q] as int) < nv1
    &&& forall|q: int| 0 <= q < c.inputs.len() ==> #[trigger] dirty[q] == c.inputs@[q]
    &&& forall|q: int| c.inputs.len() <= q < dirty.len() ==> #[trigger] dirty[q] == c.gates@[q - c.inputs.len()].out
}

/// Only the variables of `dirty` differ from their base words.
pub open spec fn writes_dirty(s: Seq<u64>, cv: Seq<Option<bool>>, dirty: Seq<usize>, wn: nat, nv1: nat) -> bool {
    forall|y: int, u: int|
        0 <= y < nv1 && 0 <= u < wn && #[trigger] at(s, wn, y, u) != base_word(cv[y]) ==> exists|q: int|
            0 <= q < dirty.len() && dirty[q] == y
}

/// Every word is its variable's base word.
pub open spec fn all_base(s: Seq<u64>, cv: Seq<Option<bool>>, wn: nat, nv1: nat) -> bool {
    forall|y: int, u: int| 0 <= y < nv1 && 0 <= u < wn ==> #[trigger] at(s, wn, y, u) == base_word(cv[y])
}

pub open spec fn plans_ok(ms: Seq<u64>, kinds: Seq<u8>, c: Cert) -> bool {
    &&& ms.len() == 16 * c.gates.len()
    &&& kinds.len() == c.gates.len()
    &&& forall|gi: int, t: int|
        0 <= gi < c.gates.len() && 0 <= t < 16 ==> #[trigger] ms[16 * gi + t] == plan_mask(c.gates@[gi].tt, t)
    &&& forall|gi: int| 0 <= gi < c.gates.len() ==> #[trigger] kinds[gi] == kind_of(c.gates@[gi].tt)
}

/// The words of block `bi` hold the simulation after the inputs `k`.
pub open spec fn holds_inputs(s: Seq<u64>, cv: Seq<Option<bool>>, c: Cert, wn: nat, nv1: nat, bi: u64, k: nat) -> bool {
    forall|y: int, u: int, j: u64|
        0 <= y < nv1 && 0 <= u < wn && j < 64 ==> #[trigger] wbit(at(s, wn, y, u), j) == st_inputs(
            cv,
            c.inputs@,
            wnum(bi, wn, u),
            j,
            k,
        )[y]
}

/// The words of block `bi` hold the simulation before gate `i`.
pub open spec fn holds_gates(s: Seq<u64>, cv: Seq<Option<bool>>, c: Cert, wn: nat, nv1: nat, bi: u64, i: nat) -> bool {
    forall|y: int, u: int, j: u64|
        0 <= y < nv1 && 0 <= u < wn && j < 64 ==> #[trigger] wbit(at(s, wn, y, u), j) == st_gates(
            cv,
            c.inputs@,
            c.gates@,
            wnum(bi, wn, u),
            j,
            i,
        )[y]
}

/// Back to the base words.
// Not inlined, and neither are `block_inputs`, `block_gates` and `block_tests`: with
// rustc 1.94.0 the sweep takes twice as long when the four are inlined into its loop
// (measured 1 December 2026, doc/hydra_star.md).
#[inline(never)]
#[allow(unused_variables)] // parameters and bindings the proofs read; erased in a cargo build
fn restore(s: &mut Vec<u64>, cv: &Vec<Option<bool>>, dirty: &Vec<usize>, wn: usize, nv1: usize)
    requires
        old(s)@.len() == nv1 * wn,
        1 <= wn <= 64,
        cv@.len() == nv1,
        forall|q: int| 0 <= q < dirty.len() ==> (#[trigger] dirty@[q] as int) < nv1,
        writes_dirty(old(s)@, cv@, dirty@, wn as nat, nv1 as nat),
    ensures
        final(s)@.len() == nv1 * wn,
        all_base(final(s)@, cv@, wn as nat, nv1 as nat),
{
    let mut r: usize = 0;
    while r < dirty.len()
        invariant
            r <= dirty.len(),
            1 <= wn <= 64,
            cv@.len() == nv1,
            s@.len() == nv1 * wn,
            forall|q: int| 0 <= q < dirty.len() ==> (#[trigger] dirty@[q] as int) < nv1,
            forall|y: int, u: int|
                0 <= y < nv1 && 0 <= u < wn && #[trigger] at(s@, wn as nat, y, u) != base_word(cv@[y]) ==> exists|
                    q: int,
                |
                    r <= q < dirty@.len() && dirty@[q] == y,
        decreases dirty.len() - r,
    {
        let x = dirty[r];
        let bw = if cv[x] == Some(true) {
            0xffff_ffff_ffff_ffffu64
        } else {
            0u64
        };
        let mut t: usize = 0;
        while t < wn
            invariant
                t <= wn,
                1 <= wn <= 64,
                cv@.len() == nv1,
                r < dirty.len(),
                x == dirty@[r as int],
                x < nv1,
                bw == base_word(cv@[x as int]),
                s@.len() == nv1 * wn,
                forall|y: int, u: int|
                    0 <= y < nv1 && 0 <= u < wn && #[trigger] at(s@, wn as nat, y, u) != base_word(cv@[y]) ==> (exists|
                        q: int,
                    |
                        r + 1 <= q < dirty@.len() && dirty@[q] == y) || (y == x && u >= t),
            decreases wn - t,
        {
            let slen = s.len();
            proof {
                lemma_idx(nv1 as nat, wn as nat, x as int, t as int);
            }
            let ghost s0 = s@;
            s.set(x * wn + t, bw);
            proof {
                assert forall|y: int, u: int|
                    0 <= y < nv1 && 0 <= u < wn && #[trigger] at(s@, wn as nat, y, u) != base_word(
                        cv@[y],
                    ) implies (exists|q: int| r + 1 <= q < dirty@.len() && dirty@[q] == y) || (y == x && u >= t + 1) by {
                    lemma_at_set(s0, wn as nat, nv1 as nat, x as int, t as int, bw, y, u);
                }
            }
            t += 1;
        }
        r += 1;
    }
    proof {
        assert forall|y: int, u: int| 0 <= y < nv1 && 0 <= u < wn implies #[trigger] at(s@, wn as nat, y, u)
            == base_word(cv@[y]) by {
            if at(s@, wn as nat, y, u) != base_word(cv@[y]) {
                let q = choose|q: int| r <= q < dirty@.len() && dirty@[q] == y;
            }
        }
    }
}

/// The input words of block `bi`.
// Not inlined: see `restore`.
#[inline(never)]
#[allow(unused_variables)] // parameters and bindings the proofs read; erased in a cargo build
fn block_inputs(
    s: &mut Vec<u64>,
    c: &Cert,
    cv: &Vec<Option<bool>>,
    dirty: &Vec<usize>,
    wn: usize,
    nv1: usize,
    bi: u64,
    nblocks: u64,
)
    requires
        old(s)@.len() == nv1 * wn,
        1 <= wn <= 64,
        cv@.len() == nv1,
        c.inputs.len() <= 62,
        bi < nblocks,
        (nblocks as nat) * (wn as nat) <= 0x100_0000_0000_0000,
        forall|k: int| #![trigger c.inputs@[k]] 0 <= k < c.inputs.len() ==> (c.inputs@[k] as int) < nv1,
        dirty_ok(dirty@, *c, nv1 as nat),
        all_base(old(s)@, cv@, wn as nat, nv1 as nat),
    ensures
        final(s)@.len() == nv1 * wn,
        writes_dirty(final(s)@, cv@, dirty@, wn as nat, nv1 as nat),
        holds_inputs(final(s)@, cv@, *c, wn as nat, nv1 as nat, bi, c.inputs.len() as nat),
{
    let n = c.inputs.len();
    let mut k: usize = 0;
    proof {
        assert forall|y: int, u: int, j: u64|
            0 <= y < nv1 && 0 <= u < wn && j < 64 implies #[trigger] wbit(at(s@, wn as nat, y, u), j) == st_inputs(
            cv@,
            c.inputs@,
            wnum(bi, wn as nat, u),
            j,
            0,
        )[y] by {
            lemma_full_words(j);
            assert(at(s@, wn as nat, y, u) == base_word(cv@[y]));
        }
    }
    while k < n
        invariant
            k <= n,
            n == c.inputs.len(),
            n <= 62,
            1 <= wn <= 64,
            cv@.len() == nv1,
            bi < nblocks,
            (nblocks as nat) * (wn as nat) <= 0x100_0000_0000_0000,
            forall|kk: int| #![trigger c.inputs@[kk]] 0 <= kk < c.inputs.len() ==> (c.inputs@[kk] as int) < nv1,
            dirty_ok(dirty@, *c, nv1 as nat),
            s@.len() == nv1 * wn,
            writes_dirty(s@, cv@, dirty@, wn as nat, nv1 as nat),
            holds_inputs(s@, cv@, *c, wn as nat, nv1 as nat, bi, k as nat),
        decreases n - k,
    {
        let x = c.inputs[k];
        assert(c.inputs@[k as int] == x);
        let mut t: usize = 0;
        while t < wn
            invariant
                k < n,
                n == c.inputs.len(),
                n <= 62,
                t <= wn,
                1 <= wn <= 64,
                cv@.len() == nv1,
                bi < nblocks,
                (nblocks as nat) * (wn as nat) <= 0x100_0000_0000_0000,
                x == c.inputs@[k as int],
                x < nv1,
                dirty_ok(dirty@, *c, nv1 as nat),
                s@.len() == nv1 * wn,
                writes_dirty(s@, cv@, dirty@, wn as nat, nv1 as nat),
                forall|y: int, u: int, j: u64|
                    0 <= y < nv1 && 0 <= u < wn && j < 64 ==> #[trigger] wbit(at(s@, wn as nat, y, u), j) == st_inputs(
                        cv@,
                        c.inputs@,
                        wnum(bi, wn as nat, u),
                        j,
                        if u < t {
                            (k + 1) as nat
                        } else {
                            k as nat
                        },
                    )[y],
            decreases wn - t,
        {
            let slen = s.len();
            proof {
                lemma_idx(nv1 as nat, wn as nat, x as int, t as int);
                assert((bi as nat) * (wn as nat) + (t as nat) < (nblocks as nat) * (wn as nat)) by (nonlinear_arith)
                    requires
                        bi < nblocks,
                        t < wn,
                ;
            }
            let w = bi * (wn as u64) + (t as u64);
            assert(w == wnum(bi, wn as nat, t as int));
            let word = input_word(k as u64, w);
            let ghost s0 = s@;
            s.set(x * wn + t, word);
            proof {
                assert forall|y: int, u: int|
                    0 <= y < nv1 && 0 <= u < wn && #[trigger] at(s@, wn as nat, y, u) != base_word(
                        cv@[y],
                    ) implies exists|q: int| 0 <= q < dirty@.len() && dirty@[q] == y by {
                    lemma_at_set(s0, wn as nat, nv1 as nat, x as int, t as int, word, y, u);
                    if y == x as int && u == t as int {
                        assert(dirty@[k as int] == c.inputs@[k as int]);
                    }
                }
                assert forall|y: int, u: int, j: u64|
                    0 <= y < nv1 && 0 <= u < wn && j < 64 implies #[trigger] wbit(at(s@, wn as nat, y, u), j)
                    == st_inputs(
                    cv@,
                    c.inputs@,
                    wnum(bi, wn as nat, u),
                    j,
                    if u < t + 1 {
                        (k + 1) as nat
                    } else {
                        k as nat
                    },
                )[y] by {
                    lemma_at_set(s0, wn as nat, nv1 as nat, x as int, t as int, word, y, u);
                    lemma_set_inputs_len(base_vals(cv@), c.inputs@, word_pat(wnum(bi, wn as nat, u), j), k as nat);
                    if u == t as int {
                        assert(wbit(at(s0, wn as nat, y, u), j) == st_inputs(
                            cv@,
                            c.inputs@,
                            wnum(bi, wn as nat, u),
                            j,
                            k as nat,
                        )[y]);
                    }
                }
            }
            t += 1;
        }
        k += 1;
    }
}

/// What the sweep needs of the gates.
pub open spec fn gates_pre(c: Cert, nv1: nat) -> bool {
    forall|i: int|
        #![trigger c.gates@[i]]
        0 <= i < c.gates.len() ==> (c.gates@[i].out as int) < nv1 && (c.gates@[i].a as int) < nv1 && (
        c.gates@[i].b as int) < nv1 && (c.gates@[i].c as int) < nv1 && (c.gates@[i].d as int) < nv1
            && c.gates@[i].tt < 65536
}

/// The gate words of block `bi`.
// Not inlined: see `restore`.
#[inline(never)]
#[allow(unused_variables)] // parameters and bindings the proofs read; erased in a cargo build
fn block_gates(
    s: &mut Vec<u64>,
    c: &Cert,
    cv: &Vec<Option<bool>>,
    dirty: &Vec<usize>,
    ms: &Vec<u64>,
    kinds: &Vec<u8>,
    wn: usize,
    nv1: usize,
    bi: u64,
)
    requires
        old(s)@.len() == nv1 * wn,
        1 <= wn <= 64,
        cv@.len() == nv1,
        gates_pre(*c, nv1 as nat),
        plans_ok(ms@, kinds@, *c),
        dirty_ok(dirty@, *c, nv1 as nat),
        writes_dirty(old(s)@, cv@, dirty@, wn as nat, nv1 as nat),
        holds_gates(old(s)@, cv@, *c, wn as nat, nv1 as nat, bi, 0),
    ensures
        final(s)@.len() == nv1 * wn,
        writes_dirty(final(s)@, cv@, dirty@, wn as nat, nv1 as nat),
        holds_gates(final(s)@, cv@, *c, wn as nat, nv1 as nat, bi, c.gates.len() as nat),
{
    let ng = c.gates.len();
    let n = c.inputs.len();
    let mut i: usize = 0;
    while i < ng
        invariant
            i <= ng,
            ng == c.gates.len(),
            n == c.inputs.len(),
            1 <= wn <= 64,
            cv@.len() == nv1,
            gates_pre(*c, nv1 as nat),
            plans_ok(ms@, kinds@, *c),
            dirty_ok(dirty@, *c, nv1 as nat),
            s@.len() == nv1 * wn,
            writes_dirty(s@, cv@, dirty@, wn as nat, nv1 as nat),
            holds_gates(s@, cv@, *c, wn as nat, nv1 as nat, bi, i as nat),
        decreases ng - i,
    {
        let g = &c.gates[i];
        assert(c.gates@[i as int] == *g);
        let mlen = ms.len();
        assert(16 * i + 16 <= mlen) by (nonlinear_arith)
            requires
                i < ng,
                mlen == 16 * ng,
        ;
        let bm = 16 * i;
        proof {
            assert forall|t: int| 0 <= t < 16 implies #[trigger] ms@[bm + t] == plan_mask(g.tt, t) by {
                assert(ms@[16 * (i as int) + t] == plan_mask(c.gates@[i as int].tt, t));
            }
        }
        let kind = kinds[i];
        let (ga, gb, gc, gd, go) = (g.a, g.b, g.c, g.d, g.out);
        let ghost tt = g.tt;
        let gm: [u64; 16] = [
            ms[bm],
            ms[bm + 1],
            ms[bm + 2],
            ms[bm + 3],
            ms[bm + 4],
            ms[bm + 5],
            ms[bm + 6],
            ms[bm + 7],
            ms[bm + 8],
            ms[bm + 9],
            ms[bm + 10],
            ms[bm + 11],
            ms[bm + 12],
            ms[bm + 13],
            ms[bm + 14],
            ms[bm + 15],
        ];
        proof {
            assert forall|q: int| 0 <= q < 16 implies #[trigger] gm@[q] == plan_mask(tt, q) by {
                assert(gm@[q] == ms@[bm + q]);
            }
            lemma_idx(nv1 as nat, wn as nat, ga as int, 0);
            lemma_idx(nv1 as nat, wn as nat, gb as int, 0);
            lemma_idx(nv1 as nat, wn as nat, gc as int, 0);
            lemma_idx(nv1 as nat, wn as nat, gd as int, 0);
            lemma_idx(nv1 as nat, wn as nat, go as int, 0);
        }
        let slen = s.len();
        let (ia, ib, ic, id, io) = (ga * wn, gb * wn, gc * wn, gd * wn, go * wn);
        let mut t: usize = 0;
        while t < wn
            invariant
                i < ng,
                ng == c.gates.len(),
                n == c.inputs.len(),
                t <= wn,
                1 <= wn <= 64,
                cv@.len() == nv1,
                *g == c.gates@[i as int],
                tt == g.tt,
                tt < 65536,
                ga == g.a,
                gb == g.b,
                gc == g.c,
                gd == g.d,
                go == g.out,
                ga < nv1,
                gb < nv1,
                gc < nv1,
                gd < nv1,
                go < nv1,
                kind == kind_of(tt),
                forall|q: int| 0 <= q < 16 ==> #[trigger] gm@[q] == plan_mask(tt, q),
                ia == ga * wn,
                ib == gb * wn,
                ic == gc * wn,
                id == gd * wn,
                io == go * wn,
                dirty_ok(dirty@, *c, nv1 as nat),
                s@.len() == nv1 * wn,
                writes_dirty(s@, cv@, dirty@, wn as nat, nv1 as nat),
                forall|y: int, u: int, j: u64|
                    0 <= y < nv1 && 0 <= u < wn && j < 64 ==> #[trigger] wbit(at(s@, wn as nat, y, u), j) == st_gates(
                        cv@,
                        c.inputs@,
                        c.gates@,
                        wnum(bi, wn as nat, u),
                        j,
                        if u < t {
                            (i + 1) as nat
                        } else {
                            i as nat
                        },
                    )[y],
            decreases wn - t,
        {
            let slen = s.len();
            proof {
                lemma_idx(nv1 as nat, wn as nat, ga as int, t as int);
                lemma_idx(nv1 as nat, wn as nat, gb as int, t as int);
                lemma_idx(nv1 as nat, wn as nat, gc as int, t as int);
                lemma_idx(nv1 as nat, wn as nat, gd as int, t as int);
                lemma_idx(nv1 as nat, wn as nat, go as int, t as int);
            }
            let xa = s[ia + t];
            let xb = s[ib + t];
            let xc = if kind >= 3 {
                s[ic + t]
            } else {
                0
            };
            let xd = if kind == 4 {
                s[id + t]
            } else {
                0
            };
            let word = gate_word(kind, &gm, xa, xb, xc, xd, Ghost(tt));
            let ghost s0 = s@;
            s.set(io + t, word);
            proof {
                assert forall|y: int, u: int|
                    0 <= y < nv1 && 0 <= u < wn && #[trigger] at(s@, wn as nat, y, u) != base_word(
                        cv@[y],
                    ) implies exists|q: int| 0 <= q < dirty@.len() && dirty@[q] == y by {
                    lemma_at_set(s0, wn as nat, nv1 as nat, go as int, t as int, word, y, u);
                    if y == go as int && u == t as int {
                        assert(dirty@[n + i] == c.gates@[(n + i) - n].out);
                    }
                }
                assert forall|y: int, u: int, j: u64|
                    0 <= y < nv1 && 0 <= u < wn && j < 64 implies #[trigger] wbit(at(s@, wn as nat, y, u), j)
                    == st_gates(
                    cv@,
                    c.inputs@,
                    c.gates@,
                    wnum(bi, wn as nat, u),
                    j,
                    if u < t + 1 {
                        (i + 1) as nat
                    } else {
                        i as nat
                    },
                )[y] by {
                    lemma_at_set(s0, wn as nat, nv1 as nat, go as int, t as int, word, y, u);
                    let wu = wnum(bi, wn as nat, u);
                    lemma_set_inputs_len(base_vals(cv@), c.inputs@, word_pat(wu, j), n as nat);
                    lemma_run_gates_len(
                        set_inputs(base_vals(cv@), c.inputs@, word_pat(wu, j), n as nat),
                        c.gates@,
                        i as nat,
                    );
                    if u == t as int {
                        let vals = st_gates(cv@, c.inputs@, c.gates@, wu, j, i as nat);
                        assert(at(s0, wn as nat, ga as int, u) == xa);
                        assert(at(s0, wn as nat, gb as int, u) == xb);
                        assert(wbit(at(s0, wn as nat, ga as int, u), j) == vals[ga as int]);
                        assert(wbit(at(s0, wn as nat, gb as int, u), j) == vals[gb as int]);
                        assert(wbit(at(s0, wn as nat, gc as int, u), j) == vals[gc as int]);
                        assert(wbit(at(s0, wn as nat, gd as int, u), j) == vals[gd as int]);
                        assert(wbit(at(s0, wn as nat, y, u), j) == vals[y]);
                        lemma_kind_ignores(tt, vals[ga as int], vals[gb as int], vals[gc as int], vals[gd as int]);
                        lemma_full_words(j);
                        if kind >= 3 {
                            assert(at(s0, wn as nat, gc as int, u) == xc);
                        }
                        if kind == 4 {
                            assert(at(s0, wn as nat, gd as int, u) == xd);
                        }
                    }
                }
            }
            t += 1;
        }
        i += 1;
    }
}

/// The test clauses on every pattern of block `bi`.
// Not inlined: see `restore`.
#[inline(never)]
#[allow(unused_variables)] // parameters and bindings the proofs read; erased in a cargo build
fn block_tests(
    f: &[Vec<i32>],
    c: &Cert,
    cv: &Vec<Option<bool>>,
    s: &Vec<u64>,
    wn: usize,
    nv1: usize,
    bi: u64,
    nblocks: u64,
    valid: u64,
) -> (ok: bool)
    requires
        s@.len() == nv1 * wn,
        1 <= wn <= 64,
        cv@.len() == nv1,
        c.inputs.len() <= 62,
        bi < nblocks,
        (nblocks as nat) * (wn as nat) <= 0x100_0000_0000_0000,
        c.inputs.len() < 6 ==> nblocks == 1 && wn == 1,
        c.inputs.len() >= 6 ==> valid == 0xffff_ffff_ffff_ffffu64,
        c.inputs.len() < 6 ==> valid == !(0xffff_ffff_ffff_ffffu64 << (1u64 << (c.inputs.len() as u64))),
        forall|q: int|
            #![trigger c.tests@[q]]
            0 <= q < c.tests.len() ==> 1 <= c.tests@[q] <= f.len() && forall|k: int|
                0 <= k < f@[c.tests@[q] - 1]@.len() ==> (#[trigger] f@[c.tests@[q] - 1]@[k]) != 0 && abs_var(
                    f@[c.tests@[q] - 1]@[k] as int,
                ) < nv1,
        holds_gates(s@, cv@, *c, wn as nat, nv1 as nat, bi, c.gates.len() as nat),
    ensures
        ok ==> forall|pat: nat|
            (bi as nat) * (wn as nat) * 64 <= pat < ((bi as nat) * (wn as nat) + (wn as nat)) * 64 && pat < pow2(
                c.inputs.len() as nat,
            ) ==> #[trigger] covered(f@, cv@, *c, pat),
{
    let n = c.inputs.len();
    let ng = c.gates.len();
    let mut t: usize = 0;
    while t < wn
        invariant
            t <= wn,
            n == c.inputs.len(),
            ng == c.gates.len(),
            s@.len() == nv1 * wn,
            1 <= wn <= 64,
            cv@.len() == nv1,
            n <= 62,
            bi < nblocks,
            (nblocks as nat) * (wn as nat) <= 0x100_0000_0000_0000,
            n < 6 ==> nblocks == 1 && wn == 1,
            n >= 6 ==> valid == 0xffff_ffff_ffff_ffffu64,
            n < 6 ==> valid == !(0xffff_ffff_ffff_ffffu64 << (1u64 << (n as u64))),
            forall|q: int|
                #![trigger c.tests@[q]]
                0 <= q < c.tests.len() ==> 1 <= c.tests@[q] <= f.len() && forall|k: int|
                    0 <= k < f@[c.tests@[q] - 1]@.len() ==> (#[trigger] f@[c.tests@[q] - 1]@[k]) != 0 && abs_var(
                        f@[c.tests@[q] - 1]@[k] as int,
                    ) < nv1,
            holds_gates(s@, cv@, *c, wn as nat, nv1 as nat, bi, ng as nat),
            forall|pat: nat|
                (bi as nat) * (wn as nat) * 64 <= pat < ((bi as nat) * (wn as nat) + (t as nat)) * 64 && pat < pow2(
                    n as nat,
                ) ==> #[trigger] covered(f@, cv@, *c, pat),
        decreases wn - t,
    {
        let af = any_false_at(f, &c.tests, s, wn, nv1, t);
        if af & valid != valid {
            return false;
        }
        proof {
            assert((bi as nat) * (wn as nat) + (t as nat) < (nblocks as nat) * (wn as nat)) by (nonlinear_arith)
                requires
                    bi < nblocks,
                    t < wn,
            ;
            let w = wnum(bi, wn as nat, t as int);
            assert(w as nat == (bi as nat) * (wn as nat) + (t as nat));
            assert forall|pat: nat|
                (bi as nat) * (wn as nat) * 64 <= pat < ((bi as nat) * (wn as nat) + (t as nat) + 1) * 64 && pat < pow2(
                    n as nat,
                ) implies #[trigger] covered(f@, cv@, *c, pat) by {
                if pat >= (w as nat) * 64 {
                    let j = (pat - (w as nat) * 64) as u64;
                    assert(word_pat(w, j) == pat);
                    if n >= 6 {
                        lemma_full_words(j);
                    } else {
                        assert(w == 0);
                        let e = 1u64 << (n as u64);
                        lemma_shl_pow2(n as u64);
                        assert(j < e);
                        let nn = n as u64;
                        assert(nn < 6u64 ==> (1u64 << nn) <= 32u64) by (bit_vector);
                        assert(e <= 32u64);
                        assert((((!(0xffff_ffff_ffff_ffffu64 << e)) >> j) & 1u64 == 1u64)) by (bit_vector)
                            requires
                                j < e,
                                e <= 32u64,
                        ;
                        assert(valid == !(0xffff_ffff_ffff_ffffu64 << e));
                    }
                    lemma_and_or_not(af, valid, j);
                    assert(wbit(af, j));
                    let q = choose|q: int|
                        0 <= q < c.tests.len() && #[trigger] clause_false_in(
                            vals_at(s@, wn as nat, nv1 as nat, t as int, j),
                            f@[c.tests@[q] - 1]@,
                        );
                    let simv = sim(cv@, c.inputs@, c.gates@, pat);
                    lemma_set_inputs_len(base_vals(cv@), c.inputs@, pat, n as nat);
                    lemma_run_gates_len(set_inputs(base_vals(cv@), c.inputs@, pat, n as nat), c.gates@, ng as nat);
                    assert forall|y: int| 0 <= y < nv1 implies #[trigger] vals_at(
                        s@,
                        wn as nat,
                        nv1 as nat,
                        t as int,
                        j,
                    )[y] == simv[y] by {
                        assert(wbit(at(s@, wn as nat, y, t as int), j) == st_gates(
                            cv@,
                            c.inputs@,
                            c.gates@,
                            w,
                            j,
                            ng as nat,
                        )[y]);
                    }
                    assert(vals_at(s@, wn as nat, nv1 as nat, t as int, j) =~= simv);
                    assert(clause_false_in(simv, f@[c.tests@[q] - 1]@));
                }
            }
        }
        t += 1;
    }
    true
}

/// What the sweep prepares once: the gates' plans, the variables it writes
/// and the shape of a block.
pub struct Plan {
    pub ms: Vec<u64>,
    pub kinds: Vec<u8>,
    pub dirty: Vec<usize>,
    /// Words of 64 patterns to a variable in a block.
    pub wn: usize,
    pub nblocks: u64,
    /// The bits of a word that are patterns.
    pub valid: u64,
}

/// The plan fits the certificate.
pub open spec fn plan_ok(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert, p: Plan) -> bool {
    &&& c.inputs.len() <= 62
    &&& sweep_pre(f, cv, c)
    &&& 1 <= p.wn <= 64
    &&& (p.nblocks as nat) * (p.wn as nat) <= 0x100_0000_0000_0000
    &&& c.inputs.len() >= 6 ==> pow2(c.inputs.len() as nat) == (p.nblocks as nat) * (p.wn as nat) * 64
    &&& c.inputs.len() < 6 ==> p.nblocks == 1 && p.wn == 1
    &&& c.inputs.len() >= 6 ==> p.valid == 0xffff_ffff_ffff_ffffu64
    &&& c.inputs.len() < 6 ==> p.valid == !(0xffff_ffff_ffff_ffffu64 << (1u64 << (c.inputs.len() as u64)))
    &&& gates_pre(c, cv.len())
    &&& plans_ok(p.ms@, p.kinds@, c)
    &&& dirty_ok(p.dirty@, c, cv.len())
}

/// Every pattern of the blocks `lo` up to `hi` makes some test clause false.
pub open spec fn range_covered(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert, wn: nat, lo: u64, hi: u64) -> bool {
    forall|pat: nat|
        (lo as nat) * wn * 64 <= pat < (hi as nat) * wn * 64 && pat < pow2(c.inputs.len() as nat) ==> #[trigger] covered(
            f,
            cv,
            c,
            pat,
        )
}

/// The sweep's plan for a certificate.
#[allow(unused_variables)] // parameters and bindings the proofs read; erased in a cargo build
fn sweep_plan(f: &[Vec<i32>], cv: &Vec<Option<bool>>, c: &Cert) -> (p: Plan)
    requires
        sweep_pre(f@, cv@, *c),
        c.inputs.len() <= 62,
    ensures
        plan_ok(f@, cv@, *c, p),
{
    let n = c.inputs.len();
    let ng = c.gates.len();
    let nv1 = cv.len();
    // the plans
    let mut ms: Vec<u64> = Vec::new();
    let mut kinds: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < ng
        invariant
            i <= ng,
            ng == c.gates.len(),
            sweep_pre(f@, cv@, *c),
            ms@.len() == 16 * i,
            kinds@.len() == i,
            forall|gi: int, t: int|
                0 <= gi < i && 0 <= t < 16 ==> #[trigger] ms@[16 * gi + t] == plan_mask(c.gates@[gi].tt, t),
            forall|gi: int| 0 <= gi < i ==> #[trigger] kinds@[gi] == kind_of(c.gates@[gi].tt),
        decreases ng - i,
    {
        let tt = c.gates[i].tt;
        assert(c.gates@[i as int].tt == tt);
        let ghost ms0 = ms@;
        plan_masks(tt, &mut ms);
        proof {
            assert forall|gi: int, t: int| 0 <= gi < i + 1 && 0 <= t < 16 implies #[trigger] ms@[16 * gi + t]
                == plan_mask(c.gates@[gi].tt, t) by {
                if gi < i {
                    assert(16 * gi + t < 16 * i) by (nonlinear_arith)
                        requires
                            0 <= gi < i,
                            0 <= t < 16,
                    ;
                    assert(ms@[16 * gi + t] == ms0[16 * gi + t]);
                } else {
                    assert(ms@[ms0.len() + t] == plan_mask(tt, t));
                }
            }
        }
        kinds.push(kind_exec(tt));
        i += 1;
    }
    // the block: wn words of 64 patterns a variable
    let lmax: usize = if nv1 <= 0x4_0000 {
        6
    } else if nv1 <= 0x40_0000 {
        4
    } else {
        0
    };
    let lw: usize = if n >= 6 {
        if n - 6 < lmax {
            n - 6
        } else {
            lmax
        }
    } else {
        0
    };
    let wn: usize = if lw == 0 {
        1
    } else if lw == 1 {
        2
    } else if lw == 2 {
        4
    } else if lw == 3 {
        8
    } else if lw == 4 {
        16
    } else if lw == 5 {
        32
    } else {
        64
    };
    proof {
        lemma2_to64();
        assert(wn as nat == pow2(lw as nat));
        assert(lw > 0 ==> nv1 * wn <= 0x400_0000) by (nonlinear_arith)
            requires
                lw > 0 ==> nv1 <= 0x40_0000,
                lw > 4 ==> nv1 <= 0x4_0000,
                lw <= 4 ==> wn <= 16,
                wn <= 64,
        ;
    }
    // the variables the sweep writes
    let mut dirty: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n == c.inputs.len(),
            dirty@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] dirty@[q] == c.inputs@[q],
        decreases n - k,
    {
        dirty.push(c.inputs[k]);
        k += 1;
    }
    let mut i: usize = 0;
    while i < ng
        invariant
            i <= ng,
            n == c.inputs.len(),
            ng == c.gates.len(),
            dirty@.len() == n + i,
            forall|q: int| 0 <= q < n ==> #[trigger] dirty@[q] == c.inputs@[q],
            forall|q: int| n <= q < n + i ==> #[trigger] dirty@[q] == c.gates@[q - n].out,
        decreases ng - i,
    {
        dirty.push(c.gates[i].out);
        i += 1;
    }
    proof {
        assert forall|q: int| 0 <= q < dirty@.len() implies (#[trigger] dirty@[q] as int) < nv1 by {
            if q < n {
                assert(dirty@[q] == c.inputs@[q]);
            } else {
                assert(dirty@[q] == c.gates@[q - n].out);
                assert(c.gates@[q - n] == c.gates@[q - n]);
            }
        }
        assert(dirty_ok(dirty@, *c, nv1 as nat));
        assert(gates_pre(*c, nv1 as nat));
        assert(plans_ok(ms@, kinds@, *c));
    }
    let nblocks: u64 = if n >= 6 {
        1u64 << ((n - 6 - lw) as u64)
    } else {
        1
    };
    let valid: u64 = if n >= 6 {
        0xffff_ffff_ffff_ffffu64
    } else {
        let nn = n as u64;
        assert(nn < 6u64 ==> (1u64 << nn) <= 32u64) by (bit_vector);
        !(0xffff_ffff_ffff_ffffu64 << (1u64 << nn))
    };
    proof {
        if n >= 6 {
            lemma_shl_pow2((n - 6 - lw) as u64);
            lemma_pow2_adds((n - 6 - lw) as nat, lw as nat);
            lemma_pow2_adds((n - 6) as nat, 6);
            lemma2_to64();
            assert(pow2(n as nat) == (nblocks as nat) * (wn as nat) * 64);
            if n < 62 {
                lemma_pow2_strictly_increases((n - 6) as nat, 56);
            }
            lemma_pow2_adds(32, 24);
            assert((nblocks as nat) * (wn as nat) <= 0x100_0000_0000_0000);
        } else {
            assert(nblocks == 1 && wn == 1);
        }
    }
    Plan { ms, kinds, dirty, wn, nblocks, valid }
}

/// The signal words fit the plan, and a word that is not its variable's base
/// word belongs to a variable that a block writes.  This holds between two
/// blocks of a sweep.
pub open spec fn sig_ok(s: Seq<u64>, cv: Seq<Option<bool>>, p: Plan) -> bool {
    &&& s.len() == cv.len() * p.wn
    &&& writes_dirty(s, cv, p.dirty@, p.wn as nat, cv.len() as nat)
}

/// The signal words of a sweep, before its first block: every word of every
/// variable is the variable's base word.
fn signals(cv: &Vec<Option<bool>>, p: &Plan) -> (s: Vec<u64>)
    requires
        1 <= p.wn <= 64,
    ensures
        sig_ok(s@, cv@, *p),
{
    let nv1 = cv.len();
    let wn = p.wn;
    let mut s: Vec<u64> = Vec::new();
    let mut x: usize = 0;
    while x < nv1
        invariant
            x <= nv1,
            nv1 == cv@.len(),
            1 <= wn <= 64,
            s@.len() == x * wn,
            forall|y: int, u: int| 0 <= y < x && 0 <= u < wn ==> #[trigger] at(s@, wn as nat, y, u) == base_word(cv@[y]),
        decreases nv1 - x,
    {
        let bw = if cv[x] == Some(true) {
            0xffff_ffff_ffff_ffffu64
        } else {
            0u64
        };
        let mut t: usize = 0;
        while t < wn
            invariant
                x < nv1,
                nv1 == cv@.len(),
                t <= wn,
                1 <= wn <= 64,
                bw == base_word(cv@[x as int]),
                s@.len() == x * wn + t,
                forall|y: int, u: int|
                    0 <= y < x && 0 <= u < wn ==> #[trigger] at(s@, wn as nat, y, u) == base_word(cv@[y]),
                forall|u: int| 0 <= u < t ==> #[trigger] s@[x * wn + u] == bw,
            decreases wn - t,
        {
            let ghost s0 = s@;
            s.push(bw);
            proof {
                assert forall|y: int, u: int| 0 <= y < x && 0 <= u < wn implies #[trigger] at(s@, wn as nat, y, u)
                    == base_word(cv@[y]) by {
                    lemma_idx(x as nat, wn as nat, y, u);
                    assert(at(s0, wn as nat, y, u) == base_word(cv@[y]));
                    assert(at(s@, wn as nat, y, u) == s0[y * wn + u]);
                }
            }
            t += 1;
        }
        proof {
            assert((x + 1) * wn == x * wn + wn) by (nonlinear_arith);
            assert forall|y: int, u: int| 0 <= y < x + 1 && 0 <= u < wn implies #[trigger] at(s@, wn as nat, y, u)
                == base_word(cv@[y]) by {
                if y == x {
                    assert(s@[x * wn + u] == bw);
                }
            }
        }
        x += 1;
    }
    proof {
        assert(writes_dirty(s@, cv@, p.dirty@, wn as nat, nv1 as nat));
    }
    s
}

/// The blocks `lo` up to `hi` of the sweep, on the signal words `s`.
#[allow(unused_variables)] // parameters and bindings the proofs read; erased in a cargo build
fn sweep_blocks(
    f: &[Vec<i32>],
    cv: &Vec<Option<bool>>,
    c: &Cert,
    p: &Plan,
    s: &mut Vec<u64>,
    lo: u64,
    hi: u64,
) -> (ok: bool)
    requires
        plan_ok(f@, cv@, *c, *p),
        lo <= hi <= p.nblocks,
        sig_ok(old(s)@, cv@, *p),
    ensures
        sig_ok(final(s)@, cv@, *p),
        ok ==> range_covered(f@, cv@, *c, p.wn as nat, lo, hi),
{
    let n = c.inputs.len();
    let ng = c.gates.len();
    let nv1 = cv.len();
    let wn = p.wn;
    let nblocks = p.nblocks;
    let valid = p.valid;
    let mut bi: u64 = lo;
    while bi < hi
        invariant
            lo <= bi <= hi,
            hi <= nblocks,
            wn == p.wn,
            n == c.inputs.len(),
            n <= 62,
            ng == c.gates.len(),
            cv@.len() == nv1,
            (nblocks as nat) * (wn as nat) <= 0x100_0000_0000_0000,
            n >= 6 ==> pow2(n as nat) == (nblocks as nat) * (wn as nat) * 64,
            n < 6 ==> nblocks == 1 && wn == 1,
            n >= 6 ==> valid == 0xffff_ffff_ffff_ffffu64,
            n < 6 ==> valid == !(0xffff_ffff_ffff_ffffu64 << (1u64 << (n as u64))),
            sweep_pre(f@, cv@, *c),
            s@.len() == nv1 * wn,
            1 <= wn <= 64,
            gates_pre(*c, nv1 as nat),
            plans_ok(p.ms@, p.kinds@, *c),
            dirty_ok(p.dirty@, *c, nv1 as nat),
            writes_dirty(s@, cv@, p.dirty@, wn as nat, nv1 as nat),
            forall|pat: nat|
                (lo as nat) * (wn as nat) * 64 <= pat < (bi as nat) * (wn as nat) * 64 && pat < pow2(n as nat)
                    ==> #[trigger] covered(f@, cv@, *c, pat),
        decreases hi - bi,
    {
        restore(s, cv, &p.dirty, wn, nv1);
        block_inputs(s, c, cv, &p.dirty, wn, nv1, bi, nblocks);
        proof {
            assert forall|y: int, u: int, j: u64|
                0 <= y < nv1 && 0 <= u < wn && j < 64 implies #[trigger] wbit(at(s@, wn as nat, y, u), j) == st_gates(
                cv@,
                c.inputs@,
                c.gates@,
                wnum(bi, wn as nat, u),
                j,
                0,
            )[y] by {
                assert(wbit(at(s@, wn as nat, y, u), j) == st_inputs(cv@, c.inputs@, wnum(bi, wn as nat, u), j, n as nat)[y]);
            }
        }
        block_gates(s, c, cv, &p.dirty, &p.ms, &p.kinds, wn, nv1, bi);
        proof {
            assert forall|q: int|
                #![trigger c.tests@[q]]
                0 <= q < c.tests.len() implies 1 <= c.tests@[q] <= f.len() && forall|kk: int|
                    0 <= kk < f@[c.tests@[q] - 1]@.len() ==> (#[trigger] f@[c.tests@[q] - 1]@[kk]) != 0 && abs_var(
                        f@[c.tests@[q] - 1]@[kk] as int,
                    ) < nv1 by {}
        }
        if !block_tests(f, c, cv, s, wn, nv1, bi, nblocks, valid) {
            return false;
        }
        proof {
            assert(((bi as nat) * (wn as nat) + (wn as nat)) * 64 == ((bi + 1) as nat) * (wn as nat) * 64)
                by (nonlinear_arith);
            assert((bi as nat) * (wn as nat) * 64 == ((bi as nat) * (wn as nat)) * 64) by (nonlinear_arith);
        }
        bi += 1;
    }
    true
}

/// The blocks of a plan are all the patterns.
proof fn lemma_all_covered(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert, p: Plan)
    requires
        plan_ok(f, cv, c, p),
        range_covered(f, cv, c, p.wn as nat, 0, p.nblocks),
    ensures
        forall|pat: nat| pat < pow2(c.inputs.len() as nat) ==> #[trigger] covered(f, cv, c, pat),
{
    let n = c.inputs.len();
    assert forall|pat: nat| pat < pow2(n as nat) implies #[trigger] covered(f, cv, c, pat) by {
        if n < 6 {
            lemma2_to64();
            lemma_pow2_strictly_increases(n as nat, 6);
        }
        assert((0u64 as nat) * (p.wn as nat) * 64 == 0);
    }
}

/// Two ranges of blocks that meet are one range.
proof fn lemma_range_join(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert, wn: nat, a: u64, b: u64, d: u64)
    requires
        range_covered(f, cv, c, wn, a, b),
        range_covered(f, cv, c, wn, b, d),
    ensures
        range_covered(f, cv, c, wn, a, d),
{
    assert forall|pat: nat|
        (a as nat) * wn * 64 <= pat < (d as nat) * wn * 64 && pat < pow2(c.inputs.len() as nat) implies #[trigger] covered(
        f,
        cv,
        c,
        pat,
    ) by {
        if pat < (b as nat) * wn * 64 {
        } else {
        }
    }
}

/// Every input pattern makes some test clause false.
fn sweep(f: &[Vec<i32>], cv: &Vec<Option<bool>>, c: &Cert) -> (ok: bool)
    requires
        sweep_pre(f@, cv@, *c),
        c.inputs.len() <= 62,
    ensures
        ok ==> forall|pat: nat| pat < pow2(c.inputs.len() as nat) ==> #[trigger] covered(f@, cv@, *c, pat),
{
    let p = sweep_plan(f, cv, c);
    let mut s = signals(cv, &p);
    if !sweep_blocks(f, cv, c, &p, &mut s, 0, p.nblocks) {
        return false;
    }
    proof {
        lemma_all_covered(f@, cv@, *c, p);
    }
    true
}

/// The predicate of the two shared atomics: any value.  No proof reads what
/// they hold, so a thread may find any number in the counter and either
/// value in the flag.
pub struct AnyValue {}

impl AtomicInvariantPredicate<(), u64, ()> for AnyValue {
    open spec fn atomic_inv(k: (), v: u64, g: ()) -> bool {
        true
    }
}

impl AtomicInvariantPredicate<(), bool, ()> for AnyValue {
    open spec fn atomic_inv(k: (), v: bool, g: ()) -> bool {
        true
    }
}

/// What the threads of a sweep share and write: the number of the next chunk
/// to take, and whether a thread has found a pattern with no false test
/// clause.
pub struct Shared {
    pub next: AtomicU64<(), (), AnyValue>,
    pub stop: AtomicBool<(), (), AnyValue>,
}

impl Shared {
    pub open spec fn wf(&self) -> bool {
        self.next.well_formed() && self.stop.well_formed()
    }
}

/// The number of a chunk no other thread has been given, while the counter
/// has not gone round.
fn take_chunk(sh: &Shared) -> u64
    requires
        sh.wf(),
{
    atomic_with_ghost!(&sh.next => fetch_add_wrapping(1); ghost g => { })
}

/// Whether a thread has asked the others to stop.
fn stop_asked(sh: &Shared) -> bool
    requires
        sh.wf(),
{
    atomic_with_ghost!(&sh.stop => load(); ghost g => { })
}

/// Ask the other threads to stop.
fn ask_stop(sh: &Shared)
    requires
        sh.wf(),
{
    atomic_with_ghost!(&sh.stop => store(true); ghost g => { })
}

/// The chunks of a sweep: chunk `k` is the blocks `b[k]` up to `b[k + 1]`,
/// and the chunks follow one another from block 0 to the last.
pub open spec fn bounds_ok(b: Seq<u64>, nblocks: u64) -> bool {
    &&& b.len() >= 1
    &&& b[0] == 0
    &&& b[b.len() - 1] == nblocks
    &&& forall|k: int| 0 <= k < b.len() - 1 ==> #[trigger] b[k] <= b[k + 1]
    &&& forall|k: int| 0 <= k < b.len() ==> #[trigger] b[k] <= nblocks
}

/// The blocks cut into chunks of equal length, about 4,096 of them, the last
/// one shorter where the length does not divide the number of blocks.
fn chunk_bounds(nblocks: u64) -> (b: Vec<u64>)
    ensures
        bounds_ok(b@, nblocks),
{
    let per: u64 = if nblocks / 4096 == 0 {
        1
    } else {
        nblocks / 4096
    };
    let mut b: Vec<u64> = Vec::new();
    b.push(0);
    let mut lo: u64 = 0;
    while lo < nblocks
        invariant
            per >= 1,
            lo <= nblocks,
            b@.len() >= 1,
            b@[0] == 0,
            b@[b@.len() - 1] == lo,
            forall|k: int| 0 <= k < b@.len() - 1 ==> #[trigger] b@[k] <= b@[k + 1],
            forall|k: int| 0 <= k < b@.len() ==> #[trigger] b@[k] <= nblocks,
        decreases nblocks - lo,
    {
        let hi: u64 = if nblocks - lo >= per {
            lo + per
        } else {
            nblocks
        };
        b.push(hi);
        lo = hi;
    }
    b
}

/// A thread's record of the chunks it swept: where `done[k]` is true, every
/// pattern of chunk `k` makes some test clause false.
pub open spec fn done_ok(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert, p: Plan, b: Seq<u64>, done: Seq<bool>) -> bool {
    &&& done.len() == b.len() - 1
    &&& forall|k: int|
        0 <= k < done.len() && #[trigger] done[k] ==> range_covered(f, cv, c, p.wn as nat, b[k], b[k + 1])
}

/// One thread of the sweep.  It takes chunks from the shared counter and
/// sweeps each, until the counter has passed the last chunk or a thread has
/// asked to stop.  It answers whether it found a pattern with no false test
/// clause, and which chunks it swept.  What the counter and the flag hold
/// decides only which chunks this thread sweeps: the record says what it did.
fn worker(f: &[Vec<i32>], cv: &Vec<Option<bool>>, c: &Cert, p: &Plan, b: &Vec<u64>, sh: &Shared) -> (r: (bool, Vec<bool>))
    requires
        plan_ok(f@, cv@, *c, *p),
        bounds_ok(b@, p.nblocks),
        sh.wf(),
    ensures
        done_ok(f@, cv@, *c, *p, b@, r.1@),
{
    let nchunks = b.len() - 1;
    let mut done: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < nchunks
        invariant
            k <= nchunks,
            done@.len() == k,
            forall|j: int| 0 <= j < k ==> !(#[trigger] done@[j]),
        decreases nchunks - k,
    {
        done.push(false);
        k += 1;
    }
    let mut s = signals(cv, p);
    let mut bad = false;
    // No thread takes more chunks than there are: each take moves the counter on.
    let mut left: usize = nchunks;
    while left > 0 && !bad
        invariant
            plan_ok(f@, cv@, *c, *p),
            bounds_ok(b@, p.nblocks),
            sh.wf(),
            nchunks == b@.len() - 1,
            sig_ok(s@, cv@, *p),
            done_ok(f@, cv@, *c, *p, b@, done@),
        decreases left,
    {
        left -= 1;
        if stop_asked(sh) {
            break ;
        }
        let k = take_chunk(sh);
        if k >= nchunks as u64 {
            break ;
        }
        let k = k as usize;
        let lo = b[k];
        let hi = b[k + 1];
        if sweep_blocks(f, cv, c, p, &mut s, lo, hi) {
            done.set(k, true);
        } else {
            ask_stop(sh);
            bad = true;
        }
    }
    (bad, done)
}

/// As [`sweep`], on `threads` threads.  The blocks are cut into chunks, and
/// every thread takes chunks from a shared counter, so a thread on a faster
/// processor sweeps more of them.  A thread that finds a pattern with no
/// false test clause asks the others to stop.  Each thread records the chunks
/// it swept, and the records are joined when the threads are: the answer is
/// true only when every chunk is in some record, or is swept here.
fn sweep_threads(f: &Arc<Vec<Vec<i32>>>, cv: &Arc<Vec<Option<bool>>>, c: &Arc<Cert>, threads: usize) -> (ok: bool)
    requires
        sweep_pre(f@, cv@, **c),
        c.inputs.len() <= 62,
    ensures
        ok ==> forall|pat: nat| pat < pow2(c.inputs.len() as nat) ==> #[trigger] covered(f@, cv@, **c, pat),
{
    let cr: &Cert = c;
    let p = Arc::new(sweep_plan(f.as_slice(), cv, cr));
    let pr: &Plan = &p;
    let b = Arc::new(chunk_bounds(p.nblocks));
    let br: &Vec<u64> = &b;
    let nchunks = b.len() - 1;
    let sh = Arc::new(
        Shared {
            next: AtomicU64::<(), (), AnyValue>::new(Ghost(()), 0, Tracked(())),
            stop: AtomicBool::<(), (), AnyValue>::new(Ghost(()), false, Tracked(())),
        },
    );
    // no more threads than chunks
    let t: usize = if threads > nchunks {
        nchunks
    } else {
        threads
    };
    let mut handles: Vec<JoinHandle<(bool, Vec<bool>)>> = Vec::new();
    let mut i: usize = 1;
    while i < t
        invariant
            plan_ok(f@, cv@, **c, *p),
            bounds_ok(b@, p.nblocks),
            sh.wf(),
            forall|j: int, r: (bool, Vec<bool>)|
                0 <= j < handles@.len() && (#[trigger] handles@[j].predicate(r)) ==> done_ok(
                    f@,
                    cv@,
                    **c,
                    *p,
                    b@,
                    r.1@,
                ),
        decreases t - i,
    {
        let f2 = f.clone();
        let cv2 = cv.clone();
        let c2 = c.clone();
        let p2 = p.clone();
        let b2 = b.clone();
        let sh2 = sh.clone();
        let h = spawn(
            move || -> (r: (bool, Vec<bool>))
                requires
                    plan_ok(f2@, cv2@, *c2, *p2),
                    bounds_ok(b2@, p2.nblocks),
                    sh2.wf(),
                ensures
                    done_ok(f2@, cv2@, *c2, *p2, b2@, r.1@),
                { worker(f2.as_slice(), &cv2, &c2, &p2, &b2, &sh2) },
        );
        handles.push(h);
        i += 1;
    }
    // this thread takes chunks too
    let (bad0, mut all) = worker(f.as_slice(), cv, cr, pr, br, &sh);
    let mut bad = bad0;
    // the other threads' records, joined to this one's
    while handles.len() > 0
        invariant
            *cr == **c,
            *pr == *p,
            *br == *b,
            done_ok(f@, cv@, **c, *p, b@, all@),
            forall|j: int, r: (bool, Vec<bool>)|
                0 <= j < handles@.len() && (#[trigger] handles@[j].predicate(r)) ==> done_ok(
                    f@,
                    cv@,
                    **c,
                    *p,
                    b@,
                    r.1@,
                ),
        decreases handles@.len(),
    {
        let ghost hs = handles@;
        let h = handles.pop().unwrap();
        match h.join() {
            Ok(r) => {
                proof {
                    assert(h == hs[hs.len() - 1]);
                }
                let (bad1, done1) = r;
                if bad1 {
                    bad = true;
                }
                let mut k: usize = 0;
                while k < all.len()
                    invariant
                        k <= all@.len(),
                        done1@.len() == all@.len(),
                        done_ok(f@, cv@, **c, *p, b@, all@),
                        done_ok(f@, cv@, **c, *p, b@, done1@),
                    decreases all@.len() - k,
                {
                    if done1[k] {
                        all.set(k, true);
                    }
                    k += 1;
                }
            },
            Err(_) => {
                bad = true;
            },
        }
    }
    if bad {
        return false;
    }
    // Every chunk in turn.  A chunk in no record is swept here: the proof does not
    // know what the counter gave the threads.
    let mut k: usize = 0;
    while k < nchunks
        invariant
            k <= nchunks,
            nchunks == b@.len() - 1,
            *cr == **c,
            *pr == *p,
            *br == *b,
            plan_ok(f@, cv@, **c, *p),
            bounds_ok(b@, p.nblocks),
            done_ok(f@, cv@, **c, *p, b@, all@),
            range_covered(f@, cv@, **c, p.wn as nat, 0, b@[k as int]),
        decreases nchunks - k,
    {
        if !all[k] {
            let mut s = signals(cv, pr);
            if !sweep_blocks(f.as_slice(), cv, cr, pr, &mut s, br[k], br[k + 1]) {
                return false;
            }
        }
        proof {
            lemma_range_join(f@, cv@, *cr, p.wn as nat, 0, b@[k as int], b@[k + 1]);
        }
        k += 1;
    }
    proof {
        lemma_all_covered(f@, cv@, *cr, *pr);
    }
    true
}

proof fn lemma_shl_pow2(e: u64)
    requires
        e < 64,
    ensures
        (1u64 << e) as nat == pow2(e as nat),
{
    lemma2_to64();
    lemma_pow2_strictly_increases(e as nat, 64);
    vstd::bits::lemma_u64_shl_is_mul(1u64, e);
}

// ---------------------------------------------------------------------------
// Soundness

/// The input pattern a model has: bit `k` is its value of input `i + k`.
pub open spec fn model_pat(a: Assignment, inputs: Seq<usize>, i: nat) -> nat
    decreases inputs.len() - i,
{
    if i >= inputs.len() {
        0
    } else {
        (if a(inputs[i as int] as nat) {
            1nat
        } else {
            0nat
        }) + 2 * model_pat(a, inputs, i + 1)
    }
}

proof fn lemma_model_pat(a: Assignment, inputs: Seq<usize>, i: nat)
    requires
        i <= inputs.len(),
    ensures
        model_pat(a, inputs, i) < pow2((inputs.len() - i) as nat),
        forall|k: nat| i + k < inputs.len() ==> #[trigger] bit(model_pat(a, inputs, i), k) == a(inputs[(i + k) as int] as nat),
    decreases inputs.len() - i,
{
    lemma2_to64();
    if i < inputs.len() {
        lemma_model_pat(a, inputs, i + 1);
        let x = model_pat(a, inputs, i);
        let rest = model_pat(a, inputs, i + 1);
        let b: nat = if a(inputs[i as int] as nat) {
            1
        } else {
            0
        };
        assert(x == b + 2 * rest);
        assert(x / 2 == rest && x % 2 == b) by {
            lemma_fundamental_div_mod_converse(x as int, 2, rest as int, b as int);
        }
        lemma_pow2_unfold((inputs.len() - i) as nat);
        assert forall|k: nat| i + k < inputs.len() implies #[trigger] bit(model_pat(a, inputs, i), k) == a(
            inputs[(i + k) as int] as nat,
        ) by {
            if k > 0 {
                assert(bit(x, k) == bit(rest, (k - 1) as nat));
                assert(bit(rest, (k - 1) as nat) == a(inputs[((i + 1) + (k - 1) as nat) as int] as nat));
            }
        }
    }
}

/// Under the model's pattern the marked variables have the model's values.
proof fn lemma_inputs_agree(
    a: Assignment,
    cv: Seq<Option<bool>>,
    inputs: Seq<usize>,
    pat: nat,
    k: nat,
)
    requires
        const_ok(a, cv),
        k <= inputs.len(),
        forall|q: nat| q < inputs.len() ==> #[trigger] bit(pat, q) == a(inputs[q as int] as nat),
    ensures
        forall|x: int|
            0 <= x < cv.len() && #[trigger] marks_inputs(marks0(cv), inputs, k)[x] ==> set_inputs(
                base_vals(cv),
                inputs,
                pat,
                k,
            )[x] == a(x as nat),
    decreases k,
{
    lemma_marks_inputs_len(marks0(cv), inputs, k);
    lemma_set_inputs_len(base_vals(cv), inputs, pat, k);
    if k == 0 {
        assert forall|x: int| 0 <= x < cv.len() && #[trigger] marks_inputs(marks0(cv), inputs, 0)[x] implies set_inputs(
            base_vals(cv),
            inputs,
            pat,
            0,
        )[x] == a(x as nat) by {
            assert(cv[x] == Some(true) || cv[x] == Some(false));
        }
    } else {
        lemma_inputs_agree(a, cv, inputs, pat, (k - 1) as nat);
        lemma_marks_inputs_len(marks0(cv), inputs, (k - 1) as nat);
        lemma_set_inputs_len(base_vals(cv), inputs, pat, (k - 1) as nat);
        assert(bit(pat, (k - 1) as nat) == a(inputs[k - 1] as nat));
    }
}

proof fn lemma_gates_agree(
    a: Assignment,
    f: Seq<Vec<i32>>,
    cv: Seq<Option<bool>>,
    m0: Seq<bool>,
    vals0: Seq<bool>,
    gates: Seq<Gate>,
    i: nat,
)
    requires
        satisfies(a, cnf_view(f)),
        const_ok(a, cv),
        i <= gates.len(),
        m0.len() == cv.len(),
        vals0.len() == cv.len(),
        forall|x: int| 0 <= x < cv.len() && #[trigger] m0[x] ==> vals0[x] == a(x as nat),
        forall|q: int| 0 <= q < gates.len() ==> #[trigger] gate_step_ok(f, cv, marks_gates(m0, gates, q as nat), gates[q]),
    ensures
        forall|x: int|
            0 <= x < cv.len() && #[trigger] marks_gates(m0, gates, i)[x] ==> run_gates(vals0, gates, i)[x] == a(x as nat),
    decreases i,
{
    lemma_marks_gates_len(m0, gates, i);
    lemma_run_gates_len(vals0, gates, i);
    if i > 0 {
        lemma_gates_agree(a, f, cv, m0, vals0, gates, (i - 1) as nat);
        lemma_marks_gates_len(m0, gates, (i - 1) as nat);
        lemma_run_gates_len(vals0, gates, (i - 1) as nat);
        let g = gates[i - 1];
        let m = marks_gates(m0, gates, (i - 1) as nat);
        let v = run_gates(vals0, gates, (i - 1) as nat);
        assert(gate_step_ok(f, cv, m, g));
        assert(gate_holds(a, g));
        assert(getv(v, g.a) == a(g.a as nat));
        assert(getv(v, g.b) == a(g.b as nat));
        assert(getv(v, g.c) == a(g.c as nat));
        assert(getv(v, g.d) == a(g.d as nat));
    }
}

proof fn lemma_esim_sound(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert, dm: Seq<bool>)
    requires
        forall|a: Assignment| satisfies(a, cnf_view(f)) ==> #[trigger] const_ok(a, cv),
        dm == marks_gates(marks_inputs(marks0(cv), c.inputs@, c.inputs.len() as nat), c.gates@, c.gates.len() as nat),
        forall|i: int|
            0 <= i < c.gates.len() ==> #[trigger] gate_step_ok(
                f,
                cv,
                marks_gates(marks_inputs(marks0(cv), c.inputs@, c.inputs.len() as nat), c.gates@, i as nat),
                c.gates@[i],
            ),
        tests_ok(f, dm, c.tests@),
        forall|pat: nat| pat < pow2(c.inputs.len() as nat) ==> #[trigger] covered(f, cv, c, pat),
    ensures
        unsatisfiable(cnf_view(f)),
{
    assert forall|a: Assignment| !#[trigger] satisfies(a, cnf_view(f)) by {
        if satisfies(a, cnf_view(f)) {
            let inputs = c.inputs@;
            let n = inputs.len() as nat;
            lemma_model_pat(a, inputs, 0);
            let pat = model_pat(a, inputs, 0);
            assert forall|q: nat| q < inputs.len() implies #[trigger] bit(pat, q) == a(inputs[q as int] as nat) by {
                assert(bit(model_pat(a, inputs, 0), q) == a(inputs[(0 + q) as int] as nat));
            }
            let mi = marks_inputs(marks0(cv), inputs, n);
            let si = set_inputs(base_vals(cv), inputs, pat, n);
            lemma_inputs_agree(a, cv, inputs, pat, n);
            lemma_marks_inputs_len(marks0(cv), inputs, n);
            lemma_set_inputs_len(base_vals(cv), inputs, pat, n);
            lemma_gates_agree(a, f, cv, mi, si, c.gates@, c.gates.len() as nat);
            assert(covered(f, cv, c, pat));
            let q = choose|q: int|
                0 <= q < c.tests.len() && 1 <= c.tests[q] <= f.len() && #[trigger] clause_false_in(
                    sim(cv, c.inputs@, c.gates@, pat),
                    f[c.tests[q] - 1]@,
                );
            let j = c.tests[q] - 1;
            let simv = sim(cv, c.inputs@, c.gates@, pat);
            lemma_marks_gates_len(mi, c.gates@, c.gates.len() as nat);
            assert forall|k: int| 0 <= k < f[j]@.len() implies !lit_true(a, #[trigger] f[j]@[k] as int) by {
                let m = f[j]@[k] as int;
                assert(lits_marked(dm, f[c.tests@[q] - 1]@));
                assert(lit_false_in(simv, m));
                assert(dm[abs_var(m)]);
            }
            lemma_false_clause(a, f, j);
        }
    }
}

/// The marks after the inputs and the gates.
pub open spec fn final_marks(cv: Seq<Option<bool>>, c: Cert) -> Seq<bool> {
    marks_gates(marks_inputs(marks0(cv), c.inputs@, c.inputs.len() as nat), c.gates@, c.gates.len() as nat)
}

/// What the checks before the sweep establish, `cv` the table of constants.
pub open spec fn static_facts(f: Seq<Vec<i32>>, cv: Seq<Option<bool>>, c: Cert) -> bool {
    &&& c.inputs.len() <= 62
    &&& forall|a: Assignment| satisfies(a, cnf_view(f)) ==> #[trigger] const_ok(a, cv)
    &&& forall|i: int|
        0 <= i < c.gates.len() ==> #[trigger] gate_step_ok(
            f,
            cv,
            marks_gates(marks_inputs(marks0(cv), c.inputs@, c.inputs.len() as nat), c.gates@, i as nat),
            c.gates@[i],
        )
    &&& tests_ok(f, final_marks(cv, c), c.tests@)
    &&& sweep_pre(f, cv, c)
}

/// The checks that need no sweep; the table of constants when they pass.
fn prepare(f: &[Vec<i32>], c: &Cert) -> (res: Option<Vec<Option<bool>>>)
    ensures
        res is Some ==> static_facts(f@, res->Some_0@, *c),
{
    if c.nv >= usize::MAX - 1 || c.inputs.len() > 62 {
        return None;
    }
    let mut cv: Vec<Option<bool>> = Vec::new();
    while cv.len() < c.nv + 1
        invariant
            c.nv < usize::MAX - 1,
            cv.len() <= c.nv + 1,
            forall|x: int| 0 <= x < cv@.len() ==> #[trigger] cv@[x] == None::<bool>,
        decreases c.nv + 1 - cv.len(),
    {
        cv.push(None);
    }
    proof {
        assert forall|a: Assignment| satisfies(a, cnf_view(f@)) implies #[trigger] const_ok(a, cv@) by {}
    }
    if !check_consts(f, &mut cv, &c.consts) {
        return None;
    }
    let mut d: Vec<bool> = Vec::new();
    let mut v: usize = 0;
    while v < cv.len()
        invariant
            v <= cv.len(),
            d@.len() == v,
            forall|x: int| 0 <= x < v ==> #[trigger] d@[x] == (cv@[x] != None::<bool>),
        decreases cv.len() - v,
    {
        d.push(cv[v] != None);
        v += 1;
    }
    proof {
        assert(d@ =~= marks0(cv@));
    }
    let ghost d0 = d@;
    if !mark_inputs(&mut d, &c.inputs) {
        return None;
    }
    let ghost d1 = d@;
    if !check_gates(f, &cv, &mut d, &c.gates) {
        return None;
    }
    if !check_tests(f, &d, &c.tests) {
        return None;
    }
    proof {
        lemma_marks_inputs_len(d0, c.inputs@, c.inputs.len() as nat);
        assert forall|i: int|
            0 <= i < c.gates.len() implies (#[trigger] c.gates@[i].out as int) < cv@.len() && (c.gates@[i].a as int)
            < cv@.len() && (c.gates@[i].b as int) < cv@.len() && (c.gates@[i].c as int) < cv@.len() && (
        c.gates@[i].d as int) < cv@.len() && c.gates@[i].tt < 65536 by {
            assert(gate_step_ok(f@, cv@, marks_gates(d1, c.gates@, i as nat), c.gates@[i]));
            lemma_marks_gates_len(d1, c.gates@, i as nat);
        }
        assert forall|q: int| 0 <= q < c.tests.len() implies 1 <= #[trigger] c.tests@[q] <= f@.len() && forall|k: int|
            0 <= k < f@[c.tests@[q] - 1]@.len() ==> (#[trigger] f@[c.tests@[q] - 1]@[k]) != 0 && abs_var(
                f@[c.tests@[q] - 1]@[k] as int,
            ) < cv@.len() by {
            lemma_marks_gates_len(d1, c.gates@, c.gates.len() as nat);
            assert(lits_marked(d@, f@[c.tests@[q] - 1]@));
        }
        assert(sweep_pre(f@, cv@, *c));
        assert(d@ == final_marks(cv@, *c));
    }
    Some(cv)
}

/// The checker's checks that need no sweep, the first part of [`check`]:
/// each constant is forced by its clause, each gate is justified by its
/// clauses and reads only variables that have a value by then, and each
/// test clause is over such variables.  It does not show the formula
/// unsatisfiable; the solver runs it on a certificate before it holds it.
#[allow(unused_variables)] // parameters and bindings the proofs read; erased in a cargo build
pub fn check_static(f: &[Vec<i32>], c: &Cert) -> (r: bool)
    ensures
        r ==> exists|cv: Seq<Option<bool>>| static_facts(f@, cv, *c),
{
    match prepare(f, c) {
        Some(cv) => {
            proof {
                assert(static_facts(f@, cv@, *c));
            }
            true
        },
        None => false,
    }
}

/// The checker.  `true` means the formula is unsatisfiable.
pub fn check(f: &[Vec<i32>], c: &Cert) -> (r: bool)
    ensures
        r ==> unsatisfiable(cnf_view(f@)),
{
    match prepare(f, c) {
        None => false,
        Some(cv) => {
            if !sweep(f, &cv, c) {
                return false;
            }
            proof {
                lemma_esim_sound(f@, cv@, *c, final_marks(cv@, *c));
            }
            true
        },
    }
}

/// The checker with the sweep divided among `threads` threads.  `true` means
/// the formula is unsatisfiable.
pub fn check_threads(f: &Arc<Vec<Vec<i32>>>, c: &Arc<Cert>, threads: usize) -> (r: bool)
    ensures
        r ==> unsatisfiable(cnf_view(f@)),
{
    let cr: &Cert = c;
    match prepare(f.as_slice(), cr) {
        None => false,
        Some(cv) => {
            let cv = Arc::new(cv);
            if !sweep_threads(f, &cv, c, threads) {
                return false;
            }
            proof {
                lemma_esim_sound(f@, cv@, *cr, final_marks(cv@, *cr));
            }
            true
        },
    }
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

fn lit(w: &str) -> Result<i32, String> {
    parse_int(w).and_then(|x| i32::try_from(x).ok()).ok_or_else(|| format!("not an integer: {w}"))
}

fn bit_word(w: &str) -> Result<bool, String> {
    match w {
        "0" => Ok(false),
        "1" => Ok(true),
        _ => Err(format!("expected 0 or 1: {w}")),
    }
}

/// The table of a function of two arguments `f`, as a function of four that
/// ignores the last two: entry `x + 2y + 4z + 8w` is `f x y`.
fn table2(f: impl Fn(bool, bool) -> bool) -> u64 {
    (0..16u64).fold(0, |t, k| if f(k % 2 == 1, k / 2 % 2 == 1) { t | (1 << k) } else { t })
}

fn clause_list(ws: &[&str]) -> Result<Vec<usize>, String> {
    ws.iter().map(|w| index(w)).collect()
}

/// Read an ESIM certificate, version 2 of the format.
pub fn parse_esim(text: &str) -> Result<Cert, String> {
    let lines: Vec<&str> = text
        .split('\n')
        .map(|l| l.trim_matches(|c: char| c.is_ascii_whitespace()))
        .filter(|l| !l.is_empty() && !l.starts_with('c'))
        .collect();
    let Some((head, rest)) = lines.split_first() else {
        return Err("empty certificate".to_string());
    };
    let hw: Vec<&str> = words(head).collect();
    if hw.len() != 7 || hw[0] != "esim" || hw[1] != "2" {
        return Err("expected the header `esim 2 <nv> <inputs> <constants> <gates> <tests>`".to_string());
    }
    let nv = index(hw[2])?;
    let mut consts = Vec::new();
    let mut inputs = Vec::new();
    let mut gates = Vec::new();
    let mut tests = Vec::new();
    for line in rest {
        let ws: Vec<&str> = words(line).collect();
        match ws.as_slice() {
            ["k", l, ci] => consts.push(Const { lit: lit(l)?, clause: index(ci)? }),
            ["i", vs @ ..] => {
                for v in vs {
                    inputs.push(index(v)?);
                }
            }
            ["g", "4", t, o, a, b, c, d, cls @ ..] => {
                let t = nat(t)?;
                if t >= 65536 {
                    return Err(format!("a table above 65535: {line}"));
                }
                gates.push(Gate {
                    out: index(o)?,
                    a: index(a)?,
                    b: index(b)?,
                    c: index(c)?,
                    d: index(d)?,
                    tt: t,
                    clauses: clause_list(cls)?,
                });
            }
            ["g", "3", t, o, a, b, c, cls @ ..] => {
                let t = nat(t)?;
                if t >= 256 {
                    return Err(format!("a table above 255: {line}"));
                }
                let a = index(a)?;
                gates.push(Gate {
                    out: index(o)?,
                    a,
                    b: index(b)?,
                    c: index(c)?,
                    d: a,
                    tt: t + 256 * t,
                    clauses: clause_list(cls)?,
                });
            }
            ["g", "x", k, o, a, b, cls @ ..] => {
                let k = bit_word(k)?;
                let a = index(a)?;
                gates.push(Gate {
                    out: index(o)?,
                    a,
                    b: index(b)?,
                    c: a,
                    d: a,
                    tt: table2(|x, y| (x ^ y) ^ k),
                    clauses: clause_list(cls)?,
                });
            }
            ["g", "b", k, o, a, cls @ ..] => {
                let k = bit_word(k)?;
                let a = index(a)?;
                gates.push(Gate { out: index(o)?, a, b: a, c: a, d: a, tt: table2(|x, _| x ^ k), clauses: clause_list(cls)? });
            }
            ["g", "a", o, a, b, cls @ ..] => {
                let (o, a, b) = (lit(o)?, lit(a)?, lit(b)?);
                let (na, nb, no) = (a < 0, b < 0, o < 0);
                let a = a.unsigned_abs() as usize;
                gates.push(Gate {
                    out: o.unsigned_abs() as usize,
                    a,
                    b: b.unsigned_abs() as usize,
                    c: a,
                    d: a,
                    tt: table2(|x, y| ((x ^ na) && (y ^ nb)) ^ no),
                    clauses: clause_list(cls)?,
                });
            }
            ["t", cls @ ..] => {
                for ci in cls {
                    tests.push(index(ci)?);
                }
            }
            _ => return Err(format!("unknown line: {line}")),
        }
    }
    if inputs.len() != index(hw[3])? || consts.len() != index(hw[4])? || gates.len() != index(hw[5])? || tests.len() != index(hw[6])? {
        return Err("the header's counts do not match the lines".to_string());
    }
    Ok(Cert { nv, consts, inputs, gates, tests })
}

//! simbench: the sweep of the sim tactic on the gates of an ESIM certificate,
//! in several forms, to compare their rates.  It evaluates the gates only
//! (no test clauses) on a fixed number of words and prints word operations
//! per second and a checksum that every form must reproduce.
//!
//!   simbench CERT.esim WORDS_LOG2 ROUNDS FORM:LW ...
//!
//! The rounds interleave the configurations, and each reports its least thread CPU time.
//!
//! FORM: solver (the loops of src/hydra_star/sim.rs, copied), kinds (the
//! same loops with AND/OR gates decoded to one operation each), neon
//! (explicit NEON, two words an instruction, unchecked rows), neon8 (the
//! same, eight words an iteration with the loads before the stores).
use std::arch::aarch64::*;
use std::time::Instant;

const LOW: [u64; 6] = [0xAAAA_AAAA_AAAA_AAAA, 0xCCCC_CCCC_CCCC_CCCC, 0xF0F0_F0F0_F0F0_F0F0,
                       0xFF00_FF00_FF00_FF00, 0xFFFF_0000_FFFF_0000, 0xFFFF_FFFF_0000_0000];

#[derive(Clone, Copy)]
enum Step {
    Xor3 { out: u32, a: u32, b: u32, k: u64 },
    Xor2 { out: u32, a: u32, k: u64 },
    And { out: u32, a: u32, ka: u64, b: u32, kb: u64, ko: u64 },
    Xor4 { out: u32, a: u32, b: u32, c: u32, k: u64 },
    Lut { out: u32, a: u32, b: u32, c: u32, e: [u64; 8] },
    Lut4 { out: u32, a: u32, b: u32, c: u32, d: u32, t: u32 },
}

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

struct Circuit {
    nsig: usize,
    inputs: Vec<u32>,
    consts: Vec<(u32, bool)>,
    steps: Vec<Step>,
    luts: Vec<[u64; 8]>,
    tables: Vec<u16>, // for Lut and Lut4 steps, in step order: the table over (a, b, c, d)
}

fn parse(text: &str) -> Circuit {
    let mut c = Circuit { nsig: 0, inputs: vec![], consts: vec![], steps: vec![], luts: vec![], tables: vec![] };
    let sgn = |l: i64| if l < 0 { !0u64 } else { 0 };
    for line in text.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        let n = |i: usize| w[i].parse::<i64>().unwrap();
        match w.first().copied() {
            Some("esim") => c.nsig = n(2) as usize + 1,
            Some("k") => c.consts.push((n(1).unsigned_abs() as u32, n(1) > 0)),
            Some("i") => c.inputs.extend(w[1..].iter().map(|v| v.parse::<u32>().unwrap())),
            Some("g") => match w[1] {
                "a" => c.steps.push(Step::And { out: n(2).unsigned_abs() as u32, a: n(3).unsigned_abs() as u32, ka: sgn(n(3)),
                                                b: n(4).unsigned_abs() as u32, kb: sgn(n(4)), ko: sgn(n(2)) }),
                "x" => c.steps.push(Step::Xor3 { out: n(3) as u32, a: n(4) as u32, b: n(5) as u32, k: if n(2) == 1 { !0 } else { 0 } }),
                "b" => c.steps.push(Step::Xor2 { out: n(3) as u32, a: n(4) as u32, k: if n(2) == 1 { !0 } else { 0 } }),
                "t" | "3" => {
                    let (tt, o, a, b, cc) = (n(2) as u16, n(3) as u32, n(4) as u32, n(5) as u32, n(6) as u32);
                    if tt == 150 || tt == 105 {
                        c.steps.push(Step::Xor4 { out: o, a, b, c: cc, k: if tt == 105 { !0 } else { 0 } });
                    } else {
                        c.steps.push(Step::Lut { out: o, a, b, c: cc, e: lut_words(tt as u8) });
                        c.tables.push(tt | tt << 8);
                    }
                }
                "u" | "4" => {
                    let tt = n(2) as u16;
                    c.luts.push(lut_words(tt as u8));
                    c.luts.push(lut_words((tt >> 8) as u8));
                    c.steps.push(Step::Lut4 { out: n(3) as u32, a: n(4) as u32, b: n(5) as u32, c: n(6) as u32, d: n(7) as u32,
                                              t: c.luts.len() as u32 - 2 });
                    c.tables.push(tt);
                }
                _ => panic!("gate {line}"),
            },
            _ => {}
        }
    }
    c
}

/// One block of the solver's sweep, its loops copied from sim.rs.
fn block_solver(c: &Circuit, sig: &mut [u64], w: usize) {
    let luts = &c.luts;
    for st in c.steps.iter() {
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
}

/// A gate decoded for the explicit forms: row offsets in words and one operation.
#[derive(Clone, Copy)]
enum Op {
    And, // a & b
    Or,
    Bic,  // a & !b
    Orn,  // a | !b
    Nand,
    Nor,
    Xor,  // a ^ b
    Xnor,
    Xor3,  // a ^ b ^ c
    Xnor3,
    Buf,
    Not,
    Lut3(u8),
    Lut4(u16),
}

#[derive(Clone, Copy)]
struct Gate {
    op: Op,
    o: u32,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

fn decode(c: &Circuit) -> Vec<Gate> {
    let mut ti = 0;
    c.steps.iter().map(|st| match *st {
        Step::Xor3 { out, a, b, k } => Gate { op: if k == 0 { Op::Xor } else { Op::Xnor }, o: out, a, b, c: a, d: a },
        Step::Xor2 { out, a, k } => Gate { op: if k == 0 { Op::Buf } else { Op::Not }, o: out, a, b: a, c: a, d: a },
        Step::Xor4 { out, a, b, c, k } => Gate { op: if k == 0 { Op::Xor3 } else { Op::Xnor3 }, o: out, a, b, c, d: a },
        Step::And { out, a, ka, b, kb, ko } => {
            // ((a ^ ka) & (b ^ kb)) ^ ko, with b the argument an operation negates
            let (op, a, b) = match (ka != 0, kb != 0, ko != 0) {
                (false, false, false) => (Op::And, a, b),
                (false, false, true) => (Op::Nand, a, b),
                (true, true, true) => (Op::Or, a, b),
                (true, true, false) => (Op::Nor, a, b),
                (false, true, false) => (Op::Bic, a, b),
                (true, false, false) => (Op::Bic, b, a),
                (false, true, true) => (Op::Orn, b, a), // !(a & !b) = !a | b
                (true, false, true) => (Op::Orn, a, b), // !(!a & b) = a | !b
            };
            Gate { op, o: out, a, b, c: a, d: a }
        }
        Step::Lut { out, a, b, c: cc, .. } => {
            ti += 1;
            Gate { op: Op::Lut3(c.tables[ti - 1] as u8), o: out, a, b, c: cc, d: a }
        }
        Step::Lut4 { out, a, b, c: cc, d, .. } => {
            ti += 1;
            Gate { op: Op::Lut4(c.tables[ti - 1]), o: out, a, b, c: cc, d }
        }
    }).collect()
}

/// The solver's loop shape with one scalar operation a gate where there is one.
fn block_kinds(gates: &[Gate], luts: &[[u64; 8]], sig: &mut [u64], w: usize) {
    let _ = luts;
    for g in gates {
        let (o, a, b, c, d) = (g.o as usize * w, g.a as usize * w, g.b as usize * w, g.c as usize * w, g.d as usize * w);
        macro_rules! pass {
            (|$x:ident, $y:ident| $e:expr) => {
                for i in 0..w {
                    let ($x, $y) = (sig[a + i], sig[b + i]);
                    sig[o + i] = $e;
                }
            };
        }
        match g.op {
            Op::And => pass!(|x, y| x & y),
            Op::Or => pass!(|x, y| x | y),
            Op::Bic => pass!(|x, y| x & !y),
            Op::Orn => pass!(|x, y| x | !y),
            Op::Nand => pass!(|x, y| !(x & y)),
            Op::Nor => pass!(|x, y| !(x | y)),
            Op::Xor => pass!(|x, y| x ^ y),
            Op::Xnor => pass!(|x, y| !(x ^ y)),
            Op::Buf => pass!(|x, _y| x),
            Op::Not => pass!(|x, _y| !x),
            Op::Xor3 => {
                for i in 0..w {
                    sig[o + i] = sig[a + i] ^ sig[b + i] ^ sig[c + i];
                }
            }
            Op::Xnor3 => {
                for i in 0..w {
                    sig[o + i] = !(sig[a + i] ^ sig[b + i] ^ sig[c + i]);
                }
            }
            Op::Lut3(t) => {
                let e = lut_words(t);
                for i in 0..w {
                    sig[o + i] = lut3_word(&e, sig[a + i], sig[b + i], sig[c + i]);
                }
            }
            Op::Lut4(t) => {
                let (e0, e1) = (lut_words(t as u8), lut_words((t >> 8) as u8));
                for i in 0..w {
                    let (av, bv, cv) = (sig[a + i], sig[b + i], sig[c + i]);
                    let f0 = lut3_word(&e0, av, bv, cv);
                    let f1 = lut3_word(&e1, av, bv, cv);
                    sig[o + i] = f0 ^ (sig[d + i] & (f0 ^ f1));
                }
            }
        }
    }
}

#[inline(always)]
unsafe fn tv(t: u16, i: u32) -> uint64x2_t {
    vdupq_n_u64(if t >> i & 1 == 1 { !0 } else { 0 })
}

/// A table of three arguments by seven selections: vbslq(m, x, y) is x where m is 1 and y where it is 0.
#[inline(always)]
unsafe fn lut3_neon(t: u16, s: u32, a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
    let m0 = vbslq_u64(a, tv(t, s + 1), tv(t, s));
    let m1 = vbslq_u64(a, tv(t, s + 3), tv(t, s + 2));
    let m2 = vbslq_u64(a, tv(t, s + 5), tv(t, s + 4));
    let m3 = vbslq_u64(a, tv(t, s + 7), tv(t, s + 6));
    vbslq_u64(c, vbslq_u64(b, m3, m2), vbslq_u64(b, m1, m0))
}

/// Explicit NEON, two words an instruction, rows by unchecked pointers.  `w` is even.
unsafe fn block_neon(gates: &[Gate], sig: *mut u64, w: usize) {
    for g in gates {
        let o = sig.add(g.o as usize * w);
        let a = sig.add(g.a as usize * w) as *const u64;
        let b = sig.add(g.b as usize * w) as *const u64;
        let c = sig.add(g.c as usize * w) as *const u64;
        let d = sig.add(g.d as usize * w) as *const u64;
        macro_rules! pass {
            (|$x:ident, $y:ident| $e:expr) => {{
                let mut i = 0;
                while i < w {
                    let ($x, $y) = (vld1q_u64(a.add(i)), vld1q_u64(b.add(i)));
                    vst1q_u64(o.add(i), $e);
                    i += 2;
                }
            }};
        }
        match g.op {
            Op::And => pass!(|x, y| vandq_u64(x, y)),
            Op::Or => pass!(|x, y| vorrq_u64(x, y)),
            Op::Bic => pass!(|x, y| vbicq_u64(x, y)),
            Op::Orn => pass!(|x, y| vornq_u64(x, y)),
            Op::Nand => pass!(|x, y| vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(vandq_u64(x, y))))),
            Op::Nor => pass!(|x, y| vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(vorrq_u64(x, y))))),
            Op::Xor => pass!(|x, y| veorq_u64(x, y)),
            Op::Xnor => pass!(|x, y| vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(veorq_u64(x, y))))),
            Op::Buf => pass!(|x, _y| x),
            Op::Not => pass!(|x, _y| vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(x)))),
            Op::Xor3 | Op::Xnor3 => {
                let k = vdupq_n_u64(if matches!(g.op, Op::Xnor3) { !0 } else { 0 });
                let mut i = 0;
                while i < w {
                    let x = veor3q_u64(vld1q_u64(a.add(i)), vld1q_u64(b.add(i)), vld1q_u64(c.add(i)));
                    vst1q_u64(o.add(i), veorq_u64(x, k));
                    i += 2;
                }
            }
            Op::Lut3(t) => {
                let mut i = 0;
                while i < w {
                    let r = lut3_neon(t as u16, 0, vld1q_u64(a.add(i)), vld1q_u64(b.add(i)), vld1q_u64(c.add(i)));
                    vst1q_u64(o.add(i), r);
                    i += 2;
                }
            }
            Op::Lut4(t) => {
                let mut i = 0;
                while i < w {
                    let (x, y, z) = (vld1q_u64(a.add(i)), vld1q_u64(b.add(i)), vld1q_u64(c.add(i)));
                    let r = vbslq_u64(vld1q_u64(d.add(i)), lut3_neon(t, 8, x, y, z), lut3_neon(t, 0, x, y, z));
                    vst1q_u64(o.add(i), r);
                    i += 2;
                }
            }
        }
    }
}

/// Explicit NEON, eight words an iteration where the row has them, the four loads of each
/// argument before the four stores.  `w` is even.
unsafe fn block_neon8(gates: &[Gate], sig: *mut u64, w: usize) {
    for g in gates {
        let o = sig.add(g.o as usize * w);
        let a = sig.add(g.a as usize * w) as *const u64;
        let b = sig.add(g.b as usize * w) as *const u64;
        let c = sig.add(g.c as usize * w) as *const u64;
        let d = sig.add(g.d as usize * w) as *const u64;
        // rows of 1, 2, 3 and 4 arguments
        macro_rules! rows {
            ([$($p:ident),+] |$($x:ident),+| $e:expr) => {{
                let f = |$($x: uint64x2_t),+| -> uint64x2_t { $e };
                let mut i = 0;
                while i + 8 <= w {
                    let r0 = f($(vld1q_u64($p.add(i))),+);
                    let r1 = f($(vld1q_u64($p.add(i + 2))),+);
                    let r2 = f($(vld1q_u64($p.add(i + 4))),+);
                    let r3 = f($(vld1q_u64($p.add(i + 6))),+);
                    vst1q_u64(o.add(i), r0);
                    vst1q_u64(o.add(i + 2), r1);
                    vst1q_u64(o.add(i + 4), r2);
                    vst1q_u64(o.add(i + 6), r3);
                    i += 8;
                }
                while i < w {
                    vst1q_u64(o.add(i), f($(vld1q_u64($p.add(i))),+));
                    i += 2;
                }
            }};
        }
        let not = |x: uint64x2_t| vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(x)));
        match g.op {
            Op::And => rows!([a, b] |x, y| vandq_u64(x, y)),
            Op::Or => rows!([a, b] |x, y| vorrq_u64(x, y)),
            Op::Bic => rows!([a, b] |x, y| vbicq_u64(x, y)),
            Op::Orn => rows!([a, b] |x, y| vornq_u64(x, y)),
            Op::Nand => rows!([a, b] |x, y| not(vandq_u64(x, y))),
            Op::Nor => rows!([a, b] |x, y| not(vorrq_u64(x, y))),
            Op::Xor => rows!([a, b] |x, y| veorq_u64(x, y)),
            Op::Xnor => rows!([a, b] |x, y| not(veorq_u64(x, y))),
            Op::Buf => rows!([a] |x| x),
            Op::Not => rows!([a] |x| not(x)),
            Op::Xor3 => rows!([a, b, c] |x, y, z| veor3q_u64(x, y, z)),
            Op::Xnor3 => rows!([a, b, c] |x, y, z| not(veor3q_u64(x, y, z))),
            Op::Lut3(t) => rows!([a, b, c] |x, y, z| lut3_neon(t as u16, 0, x, y, z)),
            Op::Lut4(t) => rows!([a, b, c, d] |x, y, z, u| vbslq_u64(u, lut3_neon(t, 8, x, y, z), lut3_neon(t, 0, x, y, z))),
        }
    }
}

extern "C" {
    fn clock_gettime_nsec_np(clock_id: u32) -> u64;
}
const CLOCK_THREAD_CPUTIME_ID: u32 = 16;

/// One timed pass of a form over 2^words_log2 words: (thread CPU seconds, wall seconds, checksum).
fn pass(c: &Circuit, gates: &[Gate], form: &str, lw: usize, words_log2: usize, sig: &mut [u64]) -> (f64, f64, u64) {
    let w = 1usize << lw;
    let nblocks = 1u64 << (words_log2 - lw);
    let t0 = Instant::now();
    let c0 = unsafe { clock_gettime_nsec_np(CLOCK_THREAD_CPUTIME_ID) };
    let mut h = 0u64;
    for blk in 0..nblocks {
        for (j, &v) in c.inputs.iter().enumerate().skip(6 + lw) {
            let val = if (blk >> (j - 6 - lw)) & 1 == 1 { !0u64 } else { 0 };
            sig[v as usize * w..(v as usize + 1) * w].fill(val);
        }
        match form {
            "solver" => block_solver(c, sig, w),
            "kinds" => block_kinds(gates, &c.luts, sig, w),
            "neon" => unsafe { block_neon(gates, sig.as_mut_ptr(), w) },
            "neon8" => unsafe { block_neon8(gates, sig.as_mut_ptr(), w) },
            _ => panic!("form"),
        }
        // fold the outputs of about 32 gates spread over the circuit into the checksum, as a sum
        // over (gate, word of the sweep), so that it is the same in every form and block size
        for (gi, g) in gates.iter().enumerate().step_by((gates.len() / 32).max(1)) {
            for x in 0..w {
                let gw = blk * w as u64 + x as u64;
                h = h.wrapping_add((sig[g.o as usize * w + x] ^ gw).wrapping_mul(0x9E37_79B9_7F4A_7C15 ^ ((gi as u64) << 1 | 1))
                                   .rotate_left((gw & 63) as u32));
            }
        }
    }
    let cpu = (unsafe { clock_gettime_nsec_np(CLOCK_THREAD_CPUTIME_ID) } - c0) as f64 * 1e-9;
    (cpu, t0.elapsed().as_secs_f64(), h)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 5 {
        eprintln!("usage: simbench CERT.esim WORDS_LOG2 ROUNDS FORM:LW ...   (FORM: solver, kinds, neon, neon8)");
        std::process::exit(2);
    }
    let c = parse(&std::fs::read_to_string(&args[1]).expect("certificate"));
    let words_log2: usize = args[2].parse().unwrap();
    let rounds: usize = args[3].parse().unwrap();
    let n = c.inputs.len();
    assert!(6 + words_log2 <= n, "more words than the circuit has patterns");
    let gates = decode(&c);
    // one buffer per configuration, set up once; the rounds interleave the configurations
    let mut cfgs: Vec<(String, usize, Vec<u64>, f64, f64, u64)> = Vec::new();
    for a in &args[4..] {
        let (form, lw) = a.split_once(':').expect("FORM:LW");
        let lw: usize = lw.parse().unwrap();
        let w = 1usize << lw;
        assert!(!form.starts_with("neon") || w >= 2, "the neon forms need two words a block");
        let mut sig = vec![0u64; c.nsig * w];
        for &(v, b) in &c.consts {
            sig[v as usize * w..(v as usize + 1) * w].fill(if b { !0 } else { 0 });
        }
        for (j, &v) in c.inputs.iter().enumerate().take(6 + lw) {
            for x in 0..w {
                sig[v as usize * w + x] = if j < 6 { LOW[j] } else if (x >> (j - 6)) & 1 == 1 { !0 } else { 0 };
            }
        }
        cfgs.push((form.to_string(), lw, sig, f64::INFINITY, f64::INFINITY, 0));
    }
    for _ in 0..rounds {
        for cfg in cfgs.iter_mut() {
            let (cpu, wall, h) = pass(&c, &gates, &cfg.0, cfg.1, words_log2, &mut cfg.2);
            cfg.3 = cfg.3.min(cpu);
            cfg.4 = cfg.4.min(wall);
            cfg.5 = h;
        }
    }
    let ops = (1u64 << words_log2) as f64 * c.steps.len() as f64;
    for (form, lw, _, cpu, wall, h) in &cfgs {
        println!("{form:7} lw={lw} w={:4} block={:5} KiB gates={} ops={ops:.3e} cpu={cpu:.4}s wall={wall:.4}s rate={:.3e}/s sum={h:016x}",
                 1usize << lw, c.nsig * (1usize << lw) * 8 / 1024, c.steps.len(), ops / cpu);
    }
}

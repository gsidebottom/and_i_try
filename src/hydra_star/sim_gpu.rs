//! The sim tactic's sweep on the GPU, with Apple's Metal (macOS only).
//!
//! The sweep goes through every input pattern of the circuit, as the CPU
//! sweep does, and asks of each whether it passes every check.  A GPU thread
//! takes one word of patterns: the *lane* inputs take their patterns inside
//! the word, and the bits of the word's number give the other inputs.  The
//! words are numbered in plain binary, not in Gray code: every thread
//! evaluates every step and check on its word.  The inputs are in the order
//! of the CPU sweep's plan ([`Sweep`]): bit q of a pattern's number is the
//! input at place q.
//!
//! Two kernels:
//!
//! * The interpreted kernel is one program for every circuit.  It reads the
//!   steps and checks from buffers and keeps every signal's value in device
//!   memory, a row for each signal with the words of a dispatch one after
//!   the other, so that the threads of a SIMD group read consecutive words.
//!   A word is 64 patterns (`ulong`).
//! * The compiled kernel is generated for the circuit and compiled when the
//!   sweep starts: each step is a line of Metal code, each signal a local
//!   variable, so the values stay in registers.  A word is 32 patterns
//!   (`uint`): the GPU's registers and integer operations are 32 bits wide.
//!   The checks come first: each check right after the steps it reads, the
//!   checks with the fewest steps first, and a SIMD group stops at a check
//!   where none of its patterns passes any more (see [`compiled_source`]).
//!
//! A pattern that passes is reported to the caller, who evaluates the
//! circuit on it again and checks the model against every clause.  When no
//! pattern passes, the caller writes the same ESIM certificate as after the
//! CPU sweep.  Every command buffer must complete without an error, and every
//! threadgroup counts itself: a sweep that dispatched fewer words, or counted
//! fewer threadgroups, than its patterns need is an error, not an exhaustion.
//!
//! The Objective-C runtime is called directly (`objc_msgSend`), so the
//! crate needs no new dependency.
//!
//! macOS keeps the kernels it compiled in a cache of its own, so the second
//! sweep of a circuit compiles its kernel in a tenth of the time or less.
//! The cache is on the compiled code, not only on the source text.  To time
//! the compile without it, set `HYDRA_SIM_GPU_SALT`: a hash of its value
//! goes into the compiled kernel as a constant that no run compares equal.

use super::{Check, GpuKernel, Step, Sweep, LOW};
use std::ffi::{c_char, c_void, CStr};
use std::fmt::Write as _;
use std::time::Instant;

type Id = *mut c_void;
type Sel = *const c_void;

#[repr(C)]
#[derive(Clone, Copy)]
struct MtlSize {
    width: usize,
    height: usize,
    depth: usize,
}

#[link(name = "objc")]
unsafe extern "C" {
    fn objc_getClass(name: *const c_char) -> Id;
    fn sel_registerName(name: *const c_char) -> Sel;
    fn objc_msgSend();
    fn objc_autoreleasePoolPush() -> *mut c_void;
    fn objc_autoreleasePoolPop(pool: *mut c_void);
}

#[link(name = "Metal", kind = "framework")]
unsafe extern "C" {
    fn MTLCreateSystemDefaultDevice() -> Id;
}

#[link(name = "Foundation", kind = "framework")]
unsafe extern "C" {}

/// `[obj selector:arg ...]`, with the argument and result types written out:
/// on arm64 `objc_msgSend` must be called through a pointer of the method's
/// own type.
macro_rules! msg {
    ($ret:ty; $obj:expr, $sel:literal $(, $arg:expr => $t:ty)*) => {{
        let f: unsafe extern "C" fn(Id, Sel $(, $t)*) -> $ret = std::mem::transmute(objc_msgSend as unsafe extern "C" fn());
        f($obj, sel_registerName(concat!($sel, "\0").as_ptr() as *const c_char) $(, $arg)*)
    }};
}

/// An object this code owns (from `new...`, `alloc`/`init...` or `retain`), released when dropped.
struct Obj(Id);

impl Drop for Obj {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe { msg![(); self.0, "release"] }
        }
    }
}

/// The objects that methods return without handing them over are freed when the pool is.
struct Pool(*mut c_void);

impl Pool {
    fn new() -> Pool {
        Pool(unsafe { objc_autoreleasePoolPush() })
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        unsafe { objc_autoreleasePoolPop(self.0) }
    }
}

fn ns_string(s: &str) -> Obj {
    unsafe {
        let a: Id = msg![Id; objc_getClass(c"NSString".as_ptr()), "alloc"];
        // NSUTF8StringEncoding
        Obj(msg![Id; a, "initWithBytes:length:encoding:", s.as_ptr() as *const c_void => *const c_void, s.len() => usize, 4usize => usize])
    }
}

fn rust_string(ns: Id) -> String {
    if ns.is_null() {
        return "(none)".into();
    }
    unsafe {
        let p: *const c_char = msg![*const c_char; ns, "UTF8String"];
        if p.is_null() { "(none)".into() } else { CStr::from_ptr(p).to_string_lossy().into_owned() }
    }
}

fn error_text(err: Id) -> String {
    if err.is_null() {
        return "no error object".into();
    }
    unsafe { rust_string(msg![Id; err, "localizedDescription"]) }
}

struct Metal {
    dev: Obj,
    queue: Obj,
    name: String,
}

impl Metal {
    fn new() -> Result<Metal, String> {
        unsafe {
            let dev = Obj(MTLCreateSystemDefaultDevice());
            if dev.0.is_null() {
                return Err("no Metal device".into());
            }
            let name = rust_string(msg![Id; dev.0, "name"]);
            let queue = Obj(msg![Id; dev.0, "newCommandQueue"]);
            if queue.0.is_null() {
                return Err("no command queue".into());
            }
            Ok(Metal { dev, queue, name })
        }
    }

    /// The pipeline of kernel `func` in the Metal source `src`, and the most threads it takes in a threadgroup.
    fn pipeline(&self, src: &str, func: &str) -> Result<(Obj, usize), String> {
        unsafe {
            let mut err: Id = std::ptr::null_mut();
            let source = ns_string(src);
            let lib = Obj(msg![Id; self.dev.0, "newLibraryWithSource:options:error:", source.0 => Id, std::ptr::null_mut::<c_void>() => Id,
                               &mut err => *mut Id]);
            if lib.0.is_null() {
                return Err(format!("the kernel does not compile: {}", error_text(err)));
            }
            let name = ns_string(func);
            let f = Obj(msg![Id; lib.0, "newFunctionWithName:", name.0 => Id]);
            if f.0.is_null() {
                return Err(format!("no kernel {} in the library", func));
            }
            let pso = Obj(msg![Id; self.dev.0, "newComputePipelineStateWithFunction:error:", f.0 => Id, &mut err => *mut Id]);
            if pso.0.is_null() {
                return Err(format!("no pipeline: {}", error_text(err)));
            }
            let most: usize = msg![usize; pso.0, "maxTotalThreadsPerThreadgroup"];
            Ok((pso, most))
        }
    }

    /// A buffer of `bytes` bytes that the CPU and the GPU share, filled with zeros.
    fn buffer(&self, bytes: usize) -> Result<Obj, String> {
        let b = Obj(unsafe { msg![Id; self.dev.0, "newBufferWithLength:options:", bytes.max(16) => usize, 0usize => usize] });
        if b.0.is_null() {
            return Err(format!("no buffer of {} bytes", bytes));
        }
        Ok(b)
    }
}

fn contents<T>(b: &Obj) -> *mut T {
    unsafe { msg![*mut c_void; b.0, "contents"] as *mut T }
}

/// A buffer holding `data`.
fn buffer_of(mtl: &Metal, data: &[u32]) -> Result<Obj, String> {
    let b = mtl.buffer(std::mem::size_of_val(data))?;
    unsafe { std::ptr::copy_nonoverlapping(data.as_ptr(), contents::<u32>(&b), data.len()) };
    Ok(b)
}

/// What the GPU sweep found.
pub(super) struct GpuSweep {
    /// A pattern that passes every check: bit j is input j's, as the caller numbers them.
    pub found: Option<u64>,
    pub timed_out: bool,
    /// The patterns of the words whose command buffers completed.
    pub tested: f64,
    /// The device, the kernel, the seconds to make them (for the compiled
    /// kernel, to generate and compile it) and the seconds on the GPU.
    pub note: String,
    /// With `masks`: for each word in the GPU's order, the patterns that pass.
    #[cfg_attr(not(test), allow(dead_code))]
    pub masks: Option<Vec<u64>>,
    /// Patterns in a word: 64 or 32.
    #[cfg_attr(not(test), allow(dead_code))]
    pub lane_bits: usize,
}

/// The signal of the input at each place of the plan: bit q of a pattern's number.
fn inputs_by_place(sw: &Sweep) -> Vec<u32> {
    sw.block_inputs.iter().chain(&sw.outer).copied().collect()
}

/// A pattern in the GPU's order (bit q: the input at place q) in the caller's (bit j: input j).
pub(super) fn caller_pattern(sw: &Sweep, p: u64) -> u64 {
    sw.place.iter().enumerate().fold(0, |pat, (j, &q)| pat | (p >> q & 1) << j)
}

/// The table of a three-argument step from its selection-tree words: bit i is entry i.
fn table_bits(e: &[u64; 8]) -> u32 {
    (0..8).fold(0, |t, i| {
        let entry = if i % 2 == 0 { e[i] } else { e[i - 1] ^ e[i] };
        t | ((entry != 0) as u32) << i
    })
}

fn flag(k: u64) -> u32 {
    (k != 0) as u32
}

const INTERPRETED: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct Params { ulong base; uint T; uint nops; uint nchecks; uint nword; uint flags; uint pad; ulong valid; };

static inline ulong K(uint f, uint b) { return 0ul - (ulong)((f >> b) & 1u); }
static inline ulong mx(ulong s, ulong x, ulong y) { return x ^ (s & (x ^ y)); }
static inline ulong l3(uint t, ulong a, ulong b, ulong c) {
    return mx(c, mx(b, mx(a, K(t, 0), K(t, 1)), mx(a, K(t, 2), K(t, 3))), mx(b, mx(a, K(t, 4), K(t, 5)), mx(a, K(t, 6), K(t, 7))));
}

// One thread a word.  Row r of a signal: s[r * T].
kernel void sweep(device ulong* sig [[buffer(0)]], device const uint* ops [[buffer(1)]], device const uint* checks [[buffer(2)]],
                  device const uint* lits [[buffer(3)]], device const uint* word_sig [[buffer(4)]], constant Params& p [[buffer(5)]],
                  device atomic_uint* res [[buffer(6)]], device uint* ans [[buffer(7)]], device ulong* masks [[buffer(8)]],
                  uint gid [[thread_position_in_grid]], uint lid [[thread_index_in_threadgroup]]) {
    if (p.flags == 0u && atomic_load_explicit(&res[0], memory_order_relaxed) != 0u) return;
    const uint T = p.T;
    device ulong* s = sig + gid;
    ulong w = p.base + gid;
    for (uint j = 0; j < p.nword; j++) s[word_sig[j] * T] = 0ul - ((w >> j) & 1ul);
    for (uint i = 0; i < p.nops; i++) {
        device const uint* o = ops + 8 * i;
        uint f = o[7];
        ulong a = s[o[2] * T];
        ulong v;
        switch (o[0]) {
        case 0: v = a ^ s[o[3] * T] ^ K(f, 0); break;
        case 1: v = a ^ K(f, 0); break;
        case 2: v = ((a ^ K(f, 0)) & (s[o[3] * T] ^ K(f, 1))) ^ K(f, 2); break;
        case 3: v = a ^ s[o[3] * T] ^ s[o[4] * T] ^ K(f, 0); break;
        case 4: v = l3(o[6], a, s[o[3] * T], s[o[4] * T]); break;
        default: {
            ulong b = s[o[3] * T], c = s[o[4] * T];
            v = mx(s[o[5] * T], l3(o[6] & 255u, a, b, c), l3(o[6] >> 8, a, b, c));
        }
        }
        s[o[1] * T] = v;
    }
    ulong m = p.valid;
    for (uint i = 0; i < p.nchecks; i++) {
        device const uint* c = checks + 8 * i;
        uint f = c[7];
        switch (c[0]) {
        case 0: m &= s[c[1] * T] ^ K(f, 0); break;
        case 1: {
            ulong any = 0ul;
            for (uint j = c[1]; j < c[1] + c[2]; j++) any |= s[lits[2 * j] * T] ^ K(lits[2 * j + 1], 0);
            m &= any;
            break;
        }
        case 2: m &= ~(s[c[1] * T] ^ s[c[2] * T] ^ s[c[3] * T] ^ K(f, 0)); break;
        case 3: m &= ~(s[c[1] * T] ^ s[c[2] * T] ^ K(f, 0)); break;
        default: m &= ~((s[c[1] * T] ^ K(f, 0)) ^ ((s[c[2] * T] ^ K(f, 1)) & (s[c[3] * T] ^ K(f, 2)))); break;
        }
    }
    if (p.flags != 0u) masks[w] = m;
    if (m != 0ul && atomic_fetch_add_explicit(&res[0], 1u, memory_order_relaxed) == 0u) {
        ans[0] = (uint)w; ans[1] = (uint)(w >> 32); ans[2] = (uint)m; ans[3] = (uint)(m >> 32);
    }
    if (lid == 0u) atomic_fetch_add_explicit(&res[1], 1u, memory_order_relaxed);
}
"#;

/// The steps and checks of the plan for the interpreted kernel: eight numbers each, and the clauses' literals.
fn encode(sw: &Sweep) -> (Vec<u32>, Vec<u32>, Vec<u32>) {
    let mut ops = Vec::with_capacity(8 * sw.steps.len());
    for st in &sw.steps {
        ops.extend_from_slice(&match *st {
            Step::Xor3 { out, a, b, k } => [0, out, a, b, 0, 0, 0, flag(k)],
            Step::Xor2 { out, a, k } => [1, out, a, 0, 0, 0, 0, flag(k)],
            Step::And { out, a, ka, b, kb, ko } => [2, out, a, b, 0, 0, 0, flag(ka) | flag(kb) << 1 | flag(ko) << 2],
            Step::Xor4 { out, a, b, c, k } => [3, out, a, b, c, 0, 0, flag(k)],
            Step::Lut { out, a, b, c, e } => [4, out, a, b, c, 0, table_bits(&e), 0],
            Step::Lut4 { out, a, b, c, d, t } => {
                let t16 = table_bits(&sw.luts[t as usize]) | table_bits(&sw.luts[t as usize + 1]) << 8;
                [5, out, a, b, c, d, t16, 0]
            }
        });
    }
    let (mut checks, mut lits) = (Vec::with_capacity(8 * sw.checks.len()), Vec::new());
    for ch in &sw.checks {
        checks.extend_from_slice(&match ch {
            Check::Lit { s, k } => [0, *s, 0, 0, 0, 0, 0, flag(*k)],
            Check::Clause(ls) => {
                let start = (lits.len() / 2) as u32;
                for &(s, k) in ls {
                    lits.extend_from_slice(&[s, flag(k)]);
                }
                [1, start, ls.len() as u32, 0, 0, 0, 0, 0]
            }
            Check::Xor3 { a, b, c, k } => [2, *a, *b, *c, 0, 0, 0, flag(*k)],
            Check::Xor2 { a, b, k } => [3, *a, *b, 0, 0, 0, 0, flag(*k)],
            Check::And { out, ko, a, ka, b, kb } => [4, *out, *a, *b, 0, 0, 0, flag(*ko) | flag(*ka) << 1 | flag(*kb) << 2],
        });
    }
    (ops, checks, lits)
}

fn hex(k: u64) -> &'static str {
    if k != 0 { "0xFFFFFFFFu" } else { "0u" }
}

/// The signals a check reads.
fn check_signals(ch: &Check) -> Vec<u32> {
    match ch {
        Check::Lit { s, .. } => vec![*s],
        Check::Clause(ls) => ls.iter().map(|&(s, _)| s).collect(),
        Check::Xor3 { a, b, c, .. } => vec![*a, *b, *c],
        Check::Xor2 { a, b, .. } => vec![*a, *b],
        Check::And { out, a, b, .. } => vec![*out, *a, *b],
    }
}

/// The steps that the checks read, in an order in which each check's steps
/// come right before it, the checks with the fewest steps first.
fn checks_first(sw: &Sweep) -> Vec<usize> {
    let mut def = vec![usize::MAX; sw.nsig];
    for (i, st) in sw.steps.iter().enumerate() {
        def[super::step_signals(st).0 as usize] = i;
    }
    let reads = |i: usize| {
        let (_, args, k) = super::step_signals(&sw.steps[i]);
        args[..k].to_vec()
    };
    // the steps each check depends on
    let mut stamp = vec![usize::MAX; sw.steps.len()];
    let mut size = vec![0usize; sw.checks.len()];
    for (ci, ch) in sw.checks.iter().enumerate() {
        let mut stack = check_signals(ch);
        while let Some(s) = stack.pop() {
            let i = def[s as usize];
            if i != usize::MAX && stamp[i] != ci {
                stamp[i] = ci;
                size[ci] += 1;
                stack.extend(reads(i));
            }
        }
    }
    let mut by_size: Vec<usize> = (0..sw.checks.len()).collect();
    by_size.sort_by_key(|&ci| (size[ci], ci));
    // depth first from each check, a step after the steps it reads
    let mut done = vec![false; sw.steps.len()];
    let mut order = Vec::new();
    for &ci in &by_size {
        let mut stack: Vec<(usize, bool)> = check_signals(&sw.checks[ci]).iter().map(|&s| def[s as usize])
            .filter(|&i| i != usize::MAX).map(|i| (i, false)).collect();
        while let Some((i, expanded)) = stack.pop() {
            if done[i] {
                continue;
            }
            if expanded {
                done[i] = true;
                order.push(i);
            } else {
                stack.push((i, true));
                stack.extend(reads(i).iter().map(|&a| def[a as usize]).filter(|&j| j != usize::MAX && !done[j]).map(|j| (j, false)));
            }
        }
    }
    order
}

/// The compiled kernel's source: the inputs, the constants, then the steps
/// that the checks read, in the order of [`checks_first`], each check right
/// after the last step it reads.  A SIMD group stops after a check where no
/// pattern of its words passes, if a tenth of the steps or more remain: the
/// patterns that pass only get fewer.  Also the most values live at once in
/// that order: those defined and still to be read.
///
/// Measured on 6 December against the plan's order with no stop, the GPU
/// time of the sweep: 2.8 times less on `mdp-36-10-unsat`, 2.7 times less
/// on `quad_res_r30_m35`, within 10% on three other refutations and on
/// `par32-4`, 14% less on `simon-r20-0`, and 6 times more on
/// `xorshift_r15_175`, 0.08 s to 0.46 s.
fn compiled_source(sw: &Sweep, lane_bits: usize, valid: u32) -> Result<(String, usize), String> {
    let nsig = sw.nsig;
    let steps: Vec<Step> = checks_first(sw).iter().map(|&i| sw.steps[i]).collect();
    // where each signal is defined: 0 for inputs and constants, i + 1 for step i
    let mut at = vec![usize::MAX; nsig];
    let inputs = inputs_by_place(sw);
    for &s in &inputs {
        at[s as usize] = 0;
    }
    for &(s, _) in &sw.consts {
        at[s as usize] = 0;
    }
    for (i, st) in steps.iter().enumerate() {
        let (out, args, k) = super::step_signals(st);
        if args[..k].iter().any(|&a| at[a as usize] > i) {
            return Err(format!("step {} reads a signal defined after it", i));
        }
        if at[out as usize] != usize::MAX {
            return Err(format!("signal {} is defined twice", out));
        }
        at[out as usize] = i + 1;
    }
    // each check after the last definition it reads
    let mut checks_at: Vec<Vec<usize>> = vec![Vec::new(); steps.len() + 1];
    for (ci, ch) in sw.checks.iter().enumerate() {
        let sigs = check_signals(ch);
        if sigs.iter().any(|&s| at[s as usize] == usize::MAX) {
            return Err(format!("check {} reads a signal that nothing defines", ci));
        }
        checks_at[sigs.iter().map(|&s| at[s as usize]).max().unwrap_or(0)].push(ci);
    }
    // the most values live at once: a value lives from its definition to its last reader
    let mut last = vec![0usize; nsig];
    for (i, st) in steps.iter().enumerate() {
        let (_, args, k) = super::step_signals(st);
        for &a in &args[..k] {
            last[a as usize] = last[a as usize].max(i + 1);
        }
    }
    for (pos, cs) in checks_at.iter().enumerate() {
        for &ci in cs {
            for s in check_signals(&sw.checks[ci]) {
                last[s as usize] = last[s as usize].max(pos);
            }
        }
    }
    let mut delta = vec![0i64; steps.len() + 2];
    for s in 0..nsig {
        if at[s] != usize::MAX && last[s] > at[s] {
            delta[at[s]] += 1;
            delta[last[s]] -= 1;
        }
    }
    let (mut live, mut most) = (0i64, 0i64);
    for d in delta {
        live += d;
        most = most.max(live);
    }

    let mut src = String::with_capacity(64 * (steps.len() + sw.checks.len()) + 2048);
    src.push_str(
        r#"#include <metal_stdlib>
using namespace metal;
static inline uint mx(uint s, uint x, uint y) { return x ^ (s & (x ^ y)); }
static inline uint e(uint t, uint i) { return 0u - ((t >> i) & 1u); }
static inline uint l3(uint t, uint a, uint b, uint c) {
    return mx(c, mx(b, mx(a, e(t, 0), e(t, 1)), mx(a, e(t, 2), e(t, 3))), mx(b, mx(a, e(t, 4), e(t, 5)), mx(a, e(t, 6), e(t, 7))));
}
static inline uint l4(uint t, uint a, uint b, uint c, uint d) { return mx(d, l3(t & 255u, a, b, c), l3(t >> 8, a, b, c)); }
kernel void sweep(device atomic_uint* res [[buffer(0)]], device uint* ans [[buffer(1)]], device uint* masks [[buffer(2)]],
                  constant ulong& base [[buffer(3)]], constant uint& flags [[buffer(4)]],
                  uint gid [[thread_position_in_grid]], uint lid [[thread_index_in_threadgroup]]) {
    if (flags == 0u && atomic_load_explicit(&res[0], memory_order_relaxed) != 0u) return;
    ulong w = base + gid;
"#,
    );
    if let Ok(salt) = std::env::var("HYDRA_SIM_GPU_SALT") {
        // FNV-1a; with the top bit set it is neither 0 nor 1, the values `flags` takes
        let h = salt.bytes().fold(0x811C_9DC5u32, |h, b| (h ^ b as u32).wrapping_mul(0x0100_0193)) | 0x8000_0000;
        let _ = writeln!(src, "    if (flags == {h}u) ans[3] = {h}u;");
    }
    const LANE32: [&str; 5] = ["0xAAAAAAAAu", "0xCCCCCCCCu", "0xF0F0F0F0u", "0xFF00FF00u", "0xFFFF0000u"];
    for (q, &s) in inputs.iter().enumerate() {
        if q < lane_bits {
            let _ = writeln!(src, "    uint v{} = {};", s, LANE32[q]);
        } else {
            let _ = writeln!(src, "    uint v{} = 0u - (uint)((w >> {}) & 1ul);", s, q - lane_bits);
        }
    }
    for &(s, b) in &sw.consts {
        let _ = writeln!(src, "    uint v{} = {};", s, if b { "0xFFFFFFFFu" } else { "0u" });
    }
    let _ = writeln!(src, "    uint m = {:#X}u;", valid);
    // an exit after the checks at a position where a tenth of the steps or more remain
    let exit_at: Vec<bool> = (0..=steps.len()).map(|p| !checks_at[p].is_empty() && 10 * (steps.len() - p) >= steps.len()).collect();
    let exit = exit_at.iter().any(|&e| e);
    if exit {
        src.push_str("    if (lid == 0u) atomic_fetch_add_explicit(&res[1], 1u, memory_order_relaxed);\n    do {\n");
    }
    let emit_checks = |src: &mut String, cs: &[usize], exit_here: bool| {
        for &ci in cs {
            let _ = match &sw.checks[ci] {
                Check::Lit { s, k } => writeln!(src, "    m &= v{} ^ {};", s, hex(*k)),
                Check::Clause(ls) => {
                    let terms: Vec<String> = ls.iter().map(|&(s, k)| format!("(v{} ^ {})", s, hex(k))).collect();
                    writeln!(src, "    m &= {};", terms.join(" | "))
                }
                Check::Xor3 { a, b, c, k } => writeln!(src, "    m &= ~(v{} ^ v{} ^ v{} ^ {});", a, b, c, hex(*k)),
                Check::Xor2 { a, b, k } => writeln!(src, "    m &= ~(v{} ^ v{} ^ {});", a, b, hex(*k)),
                Check::And { out, ko, a, ka, b, kb } => {
                    writeln!(src, "    m &= ~((v{} ^ {}) ^ ((v{} ^ {}) & (v{} ^ {})));", out, hex(*ko), a, hex(*ka), b, hex(*kb))
                }
            };
        }
        if exit_here {
            src.push_str("    if (simd_all(m == 0u)) break;\n");
        }
    };
    emit_checks(&mut src, &checks_at[0], exit_at[0]);
    for (i, st) in steps.iter().enumerate() {
        let _ = match *st {
            Step::Xor3 { out, a, b, k } => writeln!(src, "    uint v{} = v{} ^ v{} ^ {};", out, a, b, hex(k)),
            Step::Xor2 { out, a, k } => writeln!(src, "    uint v{} = v{} ^ {};", out, a, hex(k)),
            Step::And { out, a, ka, b, kb, ko } => {
                writeln!(src, "    uint v{} = ((v{} ^ {}) & (v{} ^ {})) ^ {};", out, a, hex(ka), b, hex(kb), hex(ko))
            }
            Step::Xor4 { out, a, b, c, k } => writeln!(src, "    uint v{} = v{} ^ v{} ^ v{} ^ {};", out, a, b, c, hex(k)),
            Step::Lut { out, a, b, c, e } => writeln!(src, "    uint v{} = l3({}u, v{}, v{}, v{});", out, table_bits(&e), a, b, c),
            Step::Lut4 { out, a, b, c, d, t } => {
                let t16 = table_bits(&sw.luts[t as usize]) | table_bits(&sw.luts[t as usize + 1]) << 8;
                writeln!(src, "    uint v{} = l4({}u, v{}, v{}, v{}, v{});", out, t16, a, b, c, d)
            }
        };
        emit_checks(&mut src, &checks_at[i + 1], exit_at[i + 1]);
    }
    if exit {
        src.push_str("    } while (false);\n");
    }
    src.push_str(
        r#"    if (flags != 0u) masks[w] = m;
    if (m != 0u && atomic_fetch_add_explicit(&res[0], 1u, memory_order_relaxed) == 0u) {
        ans[0] = (uint)w; ans[1] = (uint)(w >> 32); ans[2] = m; ans[3] = 0u;
    }
"#,
    );
    if !exit {
        src.push_str("    if (lid == 0u) atomic_fetch_add_explicit(&res[1], 1u, memory_order_relaxed);\n");
    }
    src.push_str("}\n");
    Ok((src, most as usize))
}

/// The bytes the interpreted kernel's rows may take.
const ROW_BYTES: usize = 1 << 30;

/// The most words in a dispatch: 2^27 patterns for the compiled kernel, a
/// few milliseconds on the GPU of an Apple M4 Pro.
pub(super) const DISPATCH_WORDS: u64 = 1 << 22;

/// The sweep of the plan `sw` on the GPU, at most `max_words` words a
/// dispatch.  With `masks`, every word's passing patterns are kept and the
/// sweep does not stop at the first (for tests; at most 2^26 words).
pub(super) fn sweep(sw: &Sweep, kernel: GpuKernel, deadline: Option<Instant>, masks: bool, max_words: u64) -> Result<GpuSweep, String> {
    let _pool = Pool::new();
    let t0 = Instant::now();
    let mtl = Metal::new()?;
    let device_s = t0.elapsed().as_secs_f64();
    let n = sw.place.len();
    let lane_bits = match kernel {
        GpuKernel::Interpreted => 6,
        GpuKernel::Compiled => 5,
    };
    // the patterns of a word that are input patterns: all, unless there are fewer inputs than lane bits
    let valid: u64 = if n >= lane_bits { if lane_bits == 6 { !0 } else { 0xFFFF_FFFF } } else { (1u64 << (1u32 << n)) - 1 };
    let word_bits = n.saturating_sub(lane_bits);
    let total: u64 = 1 << word_bits;
    if masks && word_bits > 26 {
        return Err("too many words to keep every word's mask".into());
    }
    let inputs = inputs_by_place(sw);

    // ---- the kernel and its buffers
    let (pso, most, about, per_dispatch, binds): (Obj, usize, String, u64, Vec<Obj>) = match kernel {
        GpuKernel::Interpreted => {
            let (pso, most) = mtl.pipeline(INTERPRETED, "sweep")?;
            // T words a dispatch: a row of T words for each signal, within ROW_BYTES
            let mut t = 1u64 << 18;
            while t > 1024 && sw.nsig as u64 * t * 8 > ROW_BYTES as u64 {
                t >>= 1;
            }
            let t = t.min(total).min(max_words.max(1).next_power_of_two());
            let sig = mtl.buffer(sw.nsig * t as usize * 8)?;
            // the rows that are the same in every dispatch: the lane inputs and the constants
            let rows = contents::<u64>(&sig);
            let fill = |s: u32, v: u64| unsafe { std::slice::from_raw_parts_mut(rows.add(s as usize * t as usize), t as usize).fill(v) };
            for (q, &s) in inputs.iter().enumerate().take(lane_bits) {
                fill(s, LOW[q]);
            }
            for &(s, b) in &sw.consts {
                fill(s, if b { !0 } else { 0 });
            }
            let (ops, checks, lits) = encode(sw);
            let word_sig: Vec<u32> = inputs.iter().skip(lane_bits).copied().collect();
            let binds = vec![sig, buffer_of(&mtl, &ops)?, buffer_of(&mtl, &checks)?, buffer_of(&mtl, &lits)?, buffer_of(&mtl, &word_sig)?];
            (pso, most, format!("{} words a dispatch", t), t, binds)
        }
        GpuKernel::Compiled => {
            let (src, live) = compiled_source(sw, lane_bits, valid as u32)?;
            let (pso, most) = mtl.pipeline(&src, "sweep")?;
            (pso, most, format!("source {} KB, {} values live at most", src.len() / 1024, live), total.min(max_words.max(1).next_power_of_two()),
             Vec::new())
        }
    };
    let kernel_s = t0.elapsed().as_secs_f64() - device_s;
    let res = mtl.buffer(16)?;
    let ans = mtl.buffer(16)?;
    let mask_buf = mtl.buffer(if masks { total as usize * if lane_bits == 6 { 8 } else { 4 } } else { 16 })?;
    let mut tg = 1usize;
    while tg * 2 <= most.min(1024) {
        tg *= 2;
    }
    let tg = (tg as u64).min(per_dispatch);

    // ---- the dispatches: a few to a command buffer, two command buffers in flight
    let flags: u32 = masks as u32;
    let dispatches_per_cb: u64 = match kernel {
        GpuKernel::Interpreted => 4,
        GpuKernel::Compiled => 1,
    };
    let mut inflight: std::collections::VecDeque<(Obj, u64)> = std::collections::VecDeque::new();
    let (mut next, mut done_words, mut gpu_s) = (0u64, 0u64, 0f64);
    let (mut timed_out, mut stop) = (false, false);
    let mut cbs = 0u64;
    let resp = contents::<u32>(&res);
    loop {
        while !stop && inflight.len() < 2 && next < total {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                timed_out = true;
                stop = true;
                break;
            }
            let _pool = Pool::new();
            unsafe {
                let cb: Id = msg![Id; mtl.queue.0, "commandBuffer"];
                let cb = Obj(msg![Id; cb, "retain"]);
                let enc: Id = msg![Id; cb.0, "computeCommandEncoder"];
                msg![(); enc, "setComputePipelineState:", pso.0 => Id];
                let mut words = 0u64;
                for _ in 0..dispatches_per_cb {
                    if next >= total {
                        break;
                    }
                    match kernel {
                        GpuKernel::Interpreted => {
                            for (i, b) in binds.iter().enumerate() {
                                msg![(); enc, "setBuffer:offset:atIndex:", b.0 => Id, 0usize => usize, i => usize];
                            }
                            #[repr(C)]
                            struct Params {
                                base: u64,
                                t: u32,
                                nops: u32,
                                nchecks: u32,
                                nword: u32,
                                flags: u32,
                                pad: u32,
                                valid: u64,
                            }
                            let p = Params { base: next, t: per_dispatch as u32, nops: sw.steps.len() as u32, nchecks: sw.checks.len() as u32,
                                             nword: word_bits as u32, flags, pad: 0, valid };
                            msg![(); enc, "setBytes:length:atIndex:", &p as *const Params as *const c_void => *const c_void,
                                 std::mem::size_of::<Params>() => usize, 5usize => usize];
                            for (i, b) in [&res, &ans, &mask_buf].into_iter().enumerate() {
                                msg![(); enc, "setBuffer:offset:atIndex:", b.0 => Id, 0usize => usize, 6 + i => usize];
                            }
                        }
                        GpuKernel::Compiled => {
                            for (i, b) in [&res, &ans, &mask_buf].into_iter().enumerate() {
                                msg![(); enc, "setBuffer:offset:atIndex:", b.0 => Id, 0usize => usize, i => usize];
                            }
                            msg![(); enc, "setBytes:length:atIndex:", &next as *const u64 as *const c_void => *const c_void, 8usize => usize, 3usize => usize];
                            msg![(); enc, "setBytes:length:atIndex:", &flags as *const u32 as *const c_void => *const c_void, 4usize => usize, 4usize => usize];
                        }
                    }
                    msg![(); enc, "dispatchThreadgroups:threadsPerThreadgroup:",
                         MtlSize { width: (per_dispatch / tg) as usize, height: 1, depth: 1 } => MtlSize,
                         MtlSize { width: tg as usize, height: 1, depth: 1 } => MtlSize];
                    next += per_dispatch;
                    words += per_dispatch;
                }
                msg![(); enc, "endEncoding"];
                msg![(); cb.0, "commit"];
                cbs += 1;
                inflight.push_back((cb, words));
            }
        }
        let Some((cb, words)) = inflight.pop_front() else { break };
        unsafe {
            msg![(); cb.0, "waitUntilCompleted"];
            let status: usize = msg![usize; cb.0, "status"];
            if status != 4 {
                // MTLCommandBufferStatusCompleted; 5 is Error
                return Err(format!("a command buffer ended with status {}: {}", status, error_text(msg![Id; cb.0, "error"])));
            }
            gpu_s += msg![f64; cb.0, "GPUEndTime"] - msg![f64; cb.0, "GPUStartTime"];
        }
        done_words += words;
        if !masks && unsafe { std::ptr::read_volatile(resp) } != 0 {
            stop = true;
        }
    }
    let found_count = unsafe { std::ptr::read_volatile(resp) };
    let groups = unsafe { std::ptr::read_volatile(resp.add(1)) } as u64;
    let note = format!("GPU {}, {} kernel: {}, {} threads a threadgroup; device {:.3}s, kernel {:.3}s; \
                        {} command buffers, {:.3}s on the GPU, {:.3}s in all",
                       mtl.name, match kernel { GpuKernel::Interpreted => "interpreted", GpuKernel::Compiled => "compiled" },
                       about, tg, device_s, kernel_s, cbs, gpu_s, t0.elapsed().as_secs_f64());
    let mask_words = if masks {
        let m = contents::<u32>(&mask_buf);
        Some((0..total as usize).map(|w| unsafe {
            if lane_bits == 6 { *m.add(2 * w) as u64 | (*m.add(2 * w + 1) as u64) << 32 } else { *m.add(w) as u64 }
        }).collect())
    } else {
        None
    };
    // A sweep that went to its end dispatched every word, and every threadgroup counted itself.
    if !timed_out && (masks || found_count == 0) && (next < total || groups != total / tg) {
        return Err(format!("{} of {} words dispatched and {} of {} threadgroups counted", next.min(total), total, groups, total / tg));
    }
    let found = if found_count != 0 {
        let a = contents::<u32>(&ans);
        let (w, m) = unsafe { (*a as u64 | (*a.add(1) as u64) << 32, *a.add(2) as u64 | (*a.add(3) as u64) << 32) };
        if m & valid == 0 {
            return Err("the GPU reported a word with no passing pattern".into());
        }
        Some(caller_pattern(sw, w << lane_bits | m.trailing_zeros() as u64))
    } else {
        None
    };
    Ok(GpuSweep { found, timed_out: found.is_none() && timed_out, tested: (done_words << lane_bits) as f64, note, masks: mask_words, lane_bits })
}

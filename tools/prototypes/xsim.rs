// Prototype of a "small-input circuit" stage: read a CNF, recover it as a
// circuit of 3-input XORs and AND/OR gates plus unit constraints, find the
// variables no gate defines (the inputs), and if they are few, enumerate every
// input pattern by bit-parallel simulation (64 patterns per word) until one
// satisfies all unit constraints.  The model is then rebuilt by scalar
// evaluation and checked against every clause.
//   xz -dc f.cnf.xz | xsim [threads]
use std::collections::{HashMap, HashSet};
use std::io::Read;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Instant;

#[derive(Clone)]
enum Gate {
    Xor { out: usize, a: usize, b: usize, c: bool },          // out = a ^ b ^ c
    And { out: usize, neg_out: bool, a: i32, b: i32 },        // lit(out) = lit(a) & lit(b)
}

fn main() {
    let threads: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(1);
    let t0 = Instant::now();
    let mut txt = String::new();
    std::io::stdin().read_to_string(&mut txt).unwrap();
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut nv = 0usize;
    for line in txt.lines() {
        if line.is_empty() || line.starts_with('c') || line.starts_with('p') || line.starts_with('%') { continue; }
        let mut c: Vec<i32> = line.split_whitespace().filter_map(|t| t.parse().ok()).filter(|&x| x != 0).collect();
        if c.is_empty() { continue; }
        c.sort_unstable(); c.dedup();
        for &l in &c { nv = nv.max(l.unsigned_abs() as usize); }
        clauses.push(c);
    }
    let set: HashSet<Vec<i32>> = clauses.iter().cloned().collect();
    let has2 = |x: i32, y: i32| { let mut v = vec![x, y]; v.sort_unstable(); set.contains(&v) };
    let mut used: HashSet<Vec<i32>> = HashSet::new();
    // complete 3-XORs, grouped by variable set
    let mut groups: HashMap<Vec<u32>, Vec<&Vec<i32>>> = HashMap::new();
    for c in set.iter().filter(|c| c.len() == 3) {
        let mut vs: Vec<u32> = c.iter().map(|l| l.unsigned_abs()).collect(); vs.sort_unstable();
        if vs[0] != vs[1] && vs[1] != vs[2] { groups.entry(vs).or_default().push(c); }
    }
    let mut xors: Vec<(Vec<u32>, bool)> = Vec::new();
    for (vs, cs) in &groups {
        for p in 0..2 {
            let sub: Vec<&&Vec<i32>> = cs.iter().filter(|c| c.iter().filter(|&&l| l < 0).count() % 2 == p).collect();
            if sub.len() == 4 { xors.push((vs.clone(), p == 0)); for c in sub { used.insert((**c).clone()); } }
        }
    }
    // AND-type gates: (x | -a | -b), (-x | a), (-x | b), in any polarities
    let mut ands: Vec<(i32, i32, i32)> = Vec::new();
    for c in set.iter().filter(|c| c.len() == 3) {
        if used.contains(c) { continue; }
        for i in 0..3 {
            let x = c[i]; let (l1, l2) = (c[(i + 1) % 3], c[(i + 2) % 3]);
            if has2(-x, -l1) && has2(-x, -l2) {
                ands.push((x, -l1, -l2));
                used.insert(c.clone());
                let mut b1 = vec![-x, -l1]; b1.sort_unstable(); used.insert(b1);
                let mut b2 = vec![-x, -l2]; b2.sort_unstable(); used.insert(b2);
                break;
            }
        }
    }
    let units: Vec<i32> = set.iter().filter(|c| c.len() == 1).map(|c| c[0]).collect();
    for u in &units { used.insert(vec![*u]); }
    let stray = set.len() - used.len();
    // orientation: AND/OR outputs are given; an XOR's output is its highest variable no other gate defines
    let mut def: Vec<Option<usize>> = vec![None; nv + 1];
    let mut gates: Vec<Gate> = Vec::new();
    let mut ok = true;
    for &(x, a, b) in &ands {
        let o = x.unsigned_abs() as usize;
        if def[o].is_some() { ok = false; }
        def[o] = Some(gates.len());
        gates.push(Gate::And { out: o, neg_out: x < 0, a, b });
    }
    let mut xs = xors.clone();
    xs.sort_by_key(|(vs, _)| vs[2]);
    for (vs, rhs) in &xs {
        let mut cand: Vec<usize> = vs.iter().map(|&v| v as usize).filter(|&v| def[v].is_none()).collect();
        cand.sort_unstable();
        match cand.last() {
            Some(&o) => {
                let rest: Vec<usize> = vs.iter().map(|&v| v as usize).filter(|&v| v != o).collect();
                def[o] = Some(gates.len());
                gates.push(Gate::Xor { out: o, a: rest[0], b: rest[1], c: *rhs });
            }
            None => ok = false,
        }
    }
    let inputs: Vec<usize> = (1..=nv).filter(|&v| def[v].is_none()).collect();
    // topological order
    let mut order: Vec<usize> = Vec::new();
    let mut state = vec![0u8; nv + 1];
    for &v in &inputs { state[v] = 2; }
    for start in 1..=nv {
        if state[start] != 0 { continue; }
        let mut stack = vec![(start, false)];
        while let Some((v, done)) = stack.pop() {
            if done { state[v] = 2; order.push(def[v].unwrap()); continue; }
            if state[v] == 2 { continue; }
            if state[v] == 1 { ok = false; continue; }
            state[v] = 1; stack.push((v, true));
            let ins: Vec<usize> = match &gates[def[v].unwrap()] {
                Gate::Xor { a, b, .. } => vec![*a, *b],
                Gate::And { a, b, .. } => vec![a.unsigned_abs() as usize, b.unsigned_abs() as usize],
            };
            for u in ins { if state[u] == 0 { stack.push((u, false)); } else if state[u] == 1 { ok = false; } }
        }
    }
    eprintln!("c {} vars, {} clauses: {} XOR gates, {} AND/OR gates, {} unit constraints, {} clauses in no gate; {} inputs; orientation {} ({:.0} ms)",
              nv, set.len(), xors.len(), ands.len(), units.len(), stray, inputs.len(), if ok { "acyclic" } else { "FAILED" }, t0.elapsed().as_secs_f64() * 1e3);
    if !ok || stray != 0 || inputs.len() > 40 || inputs.len() < 16 { println!("s UNKNOWN"); return; }
    const LW: usize = 10;                 // 2^10 words per block = 2^16 patterns
    const W: usize = 1 << LW;
    let nin = inputs.len();
    let nblocks: u64 = 1u64 << (nin - 6 - LW);
    let found = Arc::new(AtomicBool::new(false));
    let answer = Arc::new(AtomicU64::new(0));
    let next = Arc::new(AtomicU64::new(0));
    let tested = Arc::new(AtomicU64::new(0));
    let t1 = Instant::now();
    std::thread::scope(|sc| {
        for _ in 0..threads {
            let (gates, order, inputs, units) = (&gates, &order, &inputs, &units);
            let (found, answer, next, tested) = (found.clone(), answer.clone(), next.clone(), tested.clone());
            sc.spawn(move || {
                let mut sig = vec![0u64; (nv + 1) * W];
                const LOW: [u64; 6] = [0xAAAA_AAAA_AAAA_AAAA, 0xCCCC_CCCC_CCCC_CCCC, 0xF0F0_F0F0_F0F0_F0F0,
                                       0xFF00_FF00_FF00_FF00, 0xFFFF_0000_FFFF_0000, 0xFFFF_FFFF_0000_0000];
                for (j, &v) in inputs.iter().enumerate().take(6 + LW) {
                    for w in 0..W { sig[v * W + w] = if j < 6 { LOW[j] } else if (w >> (j - 6)) & 1 == 1 { !0 } else { 0 }; }
                }
                loop {
                    let blk = next.fetch_add(1, Ordering::Relaxed);
                    if blk >= nblocks || found.load(Ordering::Relaxed) { break; }
                    for (j, &v) in inputs.iter().enumerate().skip(6 + LW) {
                        let val = if (blk >> (j - 6 - LW)) & 1 == 1 { !0u64 } else { 0 };
                        sig[v * W..(v + 1) * W].fill(val);
                    }
                    for &g in order.iter() {
                        match &gates[g] {
                            Gate::Xor { out, a, b, c } => {
                                let k = if *c { !0u64 } else { 0 };
                                for w in 0..W { sig[out * W + w] = sig[a * W + w] ^ sig[b * W + w] ^ k; }
                            }
                            Gate::And { out, neg_out, a, b } => {
                                let (va, vb) = (a.unsigned_abs() as usize, b.unsigned_abs() as usize);
                                let (ka, kb) = (if *a < 0 { !0u64 } else { 0 }, if *b < 0 { !0u64 } else { 0 });
                                let ko = if *neg_out { !0u64 } else { 0 };
                                for w in 0..W { sig[out * W + w] = ((sig[va * W + w] ^ ka) & (sig[vb * W + w] ^ kb)) ^ ko; }
                            }
                        }
                    }
                    for w in 0..W {
                        let mut m = !0u64;
                        for &u in units.iter() {
                            let v = u.unsigned_abs() as usize;
                            m &= if u > 0 { sig[v * W + w] } else { !sig[v * W + w] };
                            if m == 0 { break; }
                        }
                        if m != 0 {
                            let pat = (blk << (6 + LW)) | ((w as u64) << 6) | m.trailing_zeros() as u64;
                            answer.store(pat, Ordering::Relaxed);
                            found.store(true, Ordering::Relaxed);
                            break;
                        }
                    }
                    tested.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
    });
    let secs = t1.elapsed().as_secs_f64();
    let done = tested.load(Ordering::Relaxed) as f64 * (1u64 << (6 + LW)) as f64;
    eprintln!("c simulated {:.3e} of {:.3e} patterns in {:.1} s on {} thread(s): {:.2e} patterns/s", done, (1u64 << nin) as f64, secs, threads, done / secs);
    if !found.load(Ordering::Relaxed) { println!("s UNKNOWN (no input pattern satisfies the outputs: unsatisfiable, uncertified)"); return; }
    let pat = answer.load(Ordering::Relaxed);
    let mut val = vec![false; nv + 1];
    for (j, &v) in inputs.iter().enumerate() { val[v] = (pat >> j) & 1 == 1; }
    for &g in &order {
        match &gates[g] {
            Gate::Xor { out, a, b, c } => val[*out] = val[*a] ^ val[*b] ^ *c,
            Gate::And { out, neg_out, a, b } => {
                let la = val[a.unsigned_abs() as usize] ^ (*a < 0);
                let lb = val[b.unsigned_abs() as usize] ^ (*b < 0);
                val[*out] = (la & lb) ^ *neg_out;
            }
        }
    }
    let sat = clauses.iter().all(|c| c.iter().any(|&l| val[l.unsigned_abs() as usize] == (l > 0)));
    eprintln!("c input pattern {:#x}: model {} all {} clauses; total {:.1} s", pat, if sat { "satisfies" } else { "FAILS" }, clauses.len(), t0.elapsed().as_secs_f64());
    println!("{}", if sat { "s SATISFIABLE" } else { "s UNKNOWN" });
}

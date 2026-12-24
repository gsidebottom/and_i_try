#!/usr/bin/env python3
"""Measurement only: a switch for the order of the XORs, in a copy of the sources of commit a407f95.

usage: patch_probe.py COPY_DIR

In the copy, the XOR stage (xor_gauss::recover_xors) and its proof writer
(parity_pbp::recover_xors) read the environment variable XOR_ORDER:

- file: the groups of clauses in the order of their first clauses;
- sorted: in the order of their variables;
- mix: in the order of a fixed scramble of the number of their first clause (the last step of
  the SplitMix64 generator, a one-to-one function of 64 bits);
- anything else: the hash table's own order, as in commit a407f95.

The first probe build (order_2026-12-24.jsonl) had the options file and sorted only; the second
one (order_mix_2026-12-24.jsonl) has the three.
"""
import sys

base = sys.argv[1]
MIX = """
/// Measurement only: the last step of SplitMix64, a one-to-one scramble of 64 bits.
pub fn probe_mix(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}
"""


def sub(path, old, new):
    s = open(path).read()
    assert s.count(old) == 1, (path, old, s.count(old))
    open(path, "w").write(s.replace(old, new))


sub(base + "/src/xor_gauss.rs",
    "    for (vars, idxs) in &groups {\n",
    "    let mut order: Vec<(&Vec<u32>, &Vec<usize>)> = groups.iter().collect();\n"
    "    match std::env::var(\"XOR_ORDER\").as_deref() {\n"
    "        Ok(\"file\") => order.sort_unstable_by_key(|g| g.1[0]),\n"
    "        Ok(\"sorted\") => order.sort_unstable_by(|a, b| a.0.cmp(b.0)),\n"
    "        Ok(\"mix\") => order.sort_unstable_by_key(|g| probe_mix(g.1[0] as u64)),\n"
    "        _ => {}\n"
    "    }\n"
    "    for (vars, idxs) in order {\n")
sub(base + "/src/xor_gauss.rs", "\n/// Reduced XOR system after Gaussian elimination (RREF).\n",
    MIX + "\n/// Reduced XOR system after Gaussian elimination (RREF).\n")
sub(base + "/src/parity_pbp.rs",
    "    for (vs, ids) in groups {\n",
    "    let mut order: Vec<(Vec<i32>, Vec<usize>)> = groups.into_iter().collect();\n"
    "    match std::env::var(\"XOR_ORDER\").as_deref() {\n"
    "        Ok(\"file\") => order.sort_unstable_by_key(|g| g.1[0]),\n"
    "        Ok(\"sorted\") => order.sort_unstable_by(|a, b| a.0.cmp(&b.0)),\n"
    "        Ok(\"mix\") => order.sort_unstable_by_key(|g| crate::xor_gauss::probe_mix(g.1[0] as u64)),\n"
    "        _ => {}\n"
    "    }\n"
    "    for (vs, ids) in order {\n")
print("patched")

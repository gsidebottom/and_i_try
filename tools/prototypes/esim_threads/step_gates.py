#!/usr/bin/env python3
"""The gates a step of the Rust ESIM checker's sweep evaluates, against the gates it has.

    python3 step_gates.py CERTIFICATE.esim ...

For a version 2 certificate it reorders the inputs as `sweep_order` in
verus/src/esim.rs does, takes the first 12 as the inputs inside a block
and the others as the bits of the block's number, and counts for each bit
the gates that depend on it.  In Gray code order bit c changes at one
block in 2^(c+1), so a step evaluates the sum of count(c) / 2^(c+1) gates
on average.  The checker passes over all the gates at every step to find
them; gate_lists_trial.patch reads a list for the bit instead.
"""
import sys
def gates_of(path):
    inputs, gates = [], []
    for line in open(path):
        p = line.split()
        if not p: continue
        if p[0] == 'esim': nv = int(p[2])
        elif p[0] == 'i': inputs += [int(x) for x in p[1:]]
        elif p[0] == 'g':
            f = p[1]
            if f == '4': out, args = int(p[3]), [int(x) for x in p[4:8]]
            elif f == '3': out, args = int(p[3]), [int(x) for x in p[4:7]]
            elif f == 'x': out, args = int(p[3]), [int(x) for x in p[4:6]]
            elif f == 'b': out, args = int(p[3]), [int(p[4])]
            elif f == 'a': out, args = abs(int(p[2])), [abs(int(p[3])), abs(int(p[4]))]
            gates.append((out, args))
    return nv, inputs, gates
for path in sys.argv[1:]:
    nv, inputs, gates = gates_of(path)
    n = len(inputs)
    inner = 6 + min(max(n - 6, 0), 6)
    sup = [0] * (nv + 1)
    for q, x in enumerate(inputs): sup[x] |= 1 << q
    dep = [0] * n
    for out, args in gates:
        m = 0
        for a in args: m |= sup[a]
        sup[out] = m
        for q in range(n):
            if m >> q & 1: dep[q] += 1
    order = sorted(range(n), key=lambda q: (dep[q], q))
    outer = n - inner
    per = [dep[q] for q in order[:outer]]          # bit c of the block number: the gates that depend on it
    avg = sum(d / 2 ** (c + 1) for c, d in enumerate(per))
    name = path.split('/')[-1].replace('.esim', '')
    kept = sum(1 for d in per)
    print(f'{name:18} inputs {n} outer {outer} gates {len(gates):6} evaluated a step on average {avg:8.1f} = {100 * avg / len(gates):4.1f}% of the gates; bit 0 has {per[0] if per else 0}, the last bit {per[-1] if per else 0}')

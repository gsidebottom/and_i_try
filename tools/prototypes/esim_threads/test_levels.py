#!/usr/bin/env python3
"""The test clauses of version 2 certificates, and the bits of the block number they depend on.

    python3 test_levels.py SCRATCH NAME ...

SCRATCH has NAME.esim in v2/ and NAME.cnf in vpar/cnf/.  The inputs are
reordered as `sweep_order` in verus/src/esim.rs does; a test clause's bits
are the outer inputs its variables depend on.  In Gray code order bit b
changes at one step in 2^(b+1), so a clause that is tested again only when
a bit it depends on changes costs its literals times the sum of 2^-(b+1)
over its bits, against its literals at every step now.  A clause that
depends on every bit gains nothing.  Its level, as the solver's sweep
keeps it, is its lowest bit.
"""
import sys, pathlib
S = pathlib.Path(sys.argv[1])
for name in sys.argv[2:]:
    cert = (S / 'v2' / (name + '.esim')).read_text().splitlines()
    cnf = (S / 'vpar/cnf' / (name + '.cnf')).read_text().splitlines()
    clauses = [tuple(int(x) for x in l.split()[:-1]) for l in cnf if l and l[0] not in 'cp%']
    inputs, gates, tests = [], [], []
    for line in cert:
        p = line.split()
        if not p: continue
        if p[0] == 'esim': nv = int(p[2])
        elif p[0] == 'i': inputs += [int(x) for x in p[1:]]
        elif p[0] == 't': tests += [int(x) for x in p[1:]]
        elif p[0] == 'g':
            f = p[1]
            if f == '4': out, args = int(p[3]), [int(x) for x in p[4:8]]
            elif f == '3': out, args = int(p[3]), [int(x) for x in p[4:7]]
            elif f == 'x': out, args = int(p[3]), [int(x) for x in p[4:6]]
            elif f == 'b': out, args = int(p[3]), [int(p[4])]
            elif f == 'a': out, args = abs(int(p[2])), [abs(int(p[3])), abs(int(p[4]))]
            gates.append((out, args))
    n = len(inputs); inner = 6 + min(max(n - 6, 0), 6)
    sup = [0] * (nv + 1)
    for q, x in enumerate(inputs): sup[x] |= 1 << q
    dep = [0] * n
    for out, args in gates:
        m = 0
        for a in args: m |= sup[a]
        sup[out] = m
        for q in range(n):
            if m >> q & 1: dep[q] += 1
    order = sorted(range(n), key=lambda q: (dep[q], q)); outer = n - inner
    bitof = {q: b for b, q in enumerate(order[:outer])}
    lits_now = 0; lits_level = 0.0; levels = []
    for t in tests:
        c = clauses[t - 1]
        m = 0
        for l in c: m |= sup[abs(l)]
        bits = [bitof[q] for q in range(n) if m >> q & 1 and q in bitof]
        lvl = min(bits) if bits else None
        levels.append(lvl)
        lits_now += len(c)
        # in Gray code order bit b changes at one step in 2^(b+1); the clause is tested again when a bit it depends on changes
        lits_level += len(c) * (sum(2.0 ** -(b + 1) for b in bits) if bits else 0)
    print(f"{name:18} test clauses {len(tests)} literals {lits_now}; levels {levels}; literal-words a step: now {lits_now}, by dependence {lits_level:.2f}")

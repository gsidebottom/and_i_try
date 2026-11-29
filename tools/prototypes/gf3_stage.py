#!/usr/bin/env python3
"""Prototype of a GF(3) stage on the SC2026 linear-equations family: recognise
one-hot ternary variables (one positive 3-clause + its three negative binary
clauses), read each forbidden-tuple group back as a linear equation mod 3,
Gaussian-eliminate over GF(3), build the Boolean model and check every clause."""
import sys, subprocess, collections, json, glob, itertools, time
B = "/Users/greg/projects/sat_benchmarks"
cfg = json.load(open(B + "/runs/main_2026_scored_duo/config.json"))
names = sorted((r["name"], h) for h, r in cfg["records"].items() if r["family"] == "linear-equations")
def solve(h):
    t0 = time.time()
    p = glob.glob(f"{B}/{h}-*.cnf.xz")[0]
    txt = subprocess.run(["xz", "-dc", p], capture_output=True, text=True).stdout
    cls = [tuple(int(x) for x in l.split() if x != "0") for l in txt.splitlines() if l and l[0] not in "cp%"]
    cls = [c for c in cls if c]
    nv = max(abs(l) for c in cls for l in c)
    amo = {frozenset((-a, -b)) for c in cls if len(c) == 2 and c[0] < 0 and c[1] < 0 for a, b in [c]}
    groups = []; val = {}                      # Boolean var -> (ternary var, value)
    for c in cls:
        if len(c) == 3 and all(l > 0 for l in c) and all(frozenset(pr) in amo for pr in itertools.combinations(c, 2)):
            g = len(groups); groups.append(tuple(sorted(c)))
            for v, x in enumerate(sorted(c)): val[x] = (g, v)
    if len(val) != nv: return "not one-hot ternary", None
    scopes = collections.defaultdict(set)
    for c in cls:
        if len(c) >= 3 and all(l < 0 for l in c) and len(c) != 2:
            tv = tuple(sorted(val[-l] for l in c))
            if len({g for g, _ in tv}) == len(c):
                scopes[tuple(g for g, _ in tv)].add(tuple(v for _, v in tv))
    eqs = []
    for sc, forb in scopes.items():
        k = len(sc); allowed = [t for t in itertools.product(range(3), repeat=k) if t not in forb]
        if len(allowed) != 3 ** (k - 1): return f"scope with {len(allowed)} allowed tuples", None
        found = None
        for co in itertools.product((1, 2), repeat=k):
            bs = {sum(c * v for c, v in zip(co, t)) % 3 for t in allowed}
            if len(bs) == 1: found = (co, bs.pop()); break
        if not found: return "scope is not an affine hyperplane", None
        eqs.append((sc, found[0], found[1]))
    n = len(groups)                              # Gaussian elimination over GF(3), dense rows as dicts
    rows = []
    for sc, co, b in eqs:
        r = collections.defaultdict(int)
        for g, c in zip(sc, co): r[g] = (r[g] + c) % 3
        rows.append(({g: c for g, c in r.items() if c}, b))
    piv = {}
    for r, b in rows:
        r = dict(r)
        while r:
            g = min(r)
            if g not in piv: break
            pr, pb = piv[g]; f = r[g]              # r -= f * pr (pr normalised to coefficient 1 at g)
            for gg, c in pr.items():
                nc = (r.get(gg, 0) - f * c) % 3
                if nc: r[gg] = nc
                else: r.pop(gg, None)
            b = (b - f * pb) % 3
        if not r:
            if b: return "inconsistent system (UNSAT)", None
            continue
        g = min(r); inv = 1 if r[g] == 1 else 2     # 2 * 2 = 1 mod 3
        piv[g] = ({gg: (c * inv) % 3 for gg, c in r.items()}, (b * inv) % 3)
    x = [0] * n                                    # free variables 0; back-substitute from the last pivot
    for g in sorted(piv, reverse=True):
        pr, pb = piv[g]
        x[g] = (pb - sum(c * x[gg] for gg, c in pr.items() if gg != g)) % 3
    model = {v: False for v in range(1, nv + 1)}
    for g, grp in enumerate(groups): model[grp[x[g]]] = True
    ok = all(any(model[abs(l)] == (l > 0) for l in c) for c in cls)
    return (f"SAT, model satisfies all {len(cls)} clauses" if ok else "MODEL FAILS"), (n, len(eqs), len(piv), time.time() - t0)
for name, h in names:
    msg, st = solve(h)
    print(f"{name:14s} {msg}" + (f"; {st[0]} ternary vars, {st[1]} equations, rank {st[2]}, {st[3]:.2f} s" if st else ""))

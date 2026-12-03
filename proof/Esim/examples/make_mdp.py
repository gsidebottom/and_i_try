#!/usr/bin/env python3
"""A parity-with-noise formula in the encoding of the SAT Competition "mdp"
family, and an ESIM certificate for it written from its construction, for
the ESIM examples.

  make_mdp.py K [esim=FILE] > formula.cnf

Twelve equations over eight secret bits: d_j = x_a xor x_b xor x_c xor o_j is
the disagreement of equation j, an XOR on four variables.  A counter of the
d_j is made of OR and AND gates and table gates s' = p or (d and q),
functions of three variables.  A unit clause asks for at most K
disagreements.  The least number of disagreements over all secrets is 2:
K = 1 is unsatisfiable, K = 2 satisfiable.

esim=F  write to F the certificate that reads the circuit as it was built:
        the secret bits are the inputs, every gate is a `g` line,
        and the final unit clause is the one test clause."""
import sys
EQS = [((3, 5, 6), 0), ((1, 4, 7), 0), ((1, 4, 6), 0), ((2, 3, 4), 0), ((1, 5, 7), 0),
       ((1, 2, 6), 1), ((3, 4, 7), 1), ((2, 5, 8), 0), ((1, 2, 3), 0), ((1, 2, 7), 0),
       ((2, 3, 7), 1), ((4, 5, 6), 0)]
k = int(sys.argv[1])
esim = next((o[5:] for o in sys.argv[2:] if o.startswith("esim=")), None)
cls, gates, nv = [], [], [8]
def add(*cs):
    first = len(cls) + 1
    cls.extend(list(c) for c in cs)
    return " ".join(map(str, range(first, len(cls) + 1)))
def var():
    nv[0] += 1
    return nv[0]
s = [None] * (k + 2)          # s[j]: at least j disagreements so far; None is false
for xs, o in EQS:
    d = var()
    vs = list(xs) + [d]
    ids = add(*[[-vs[i] if m >> i & 1 else vs[i] for i in range(4)] for m in range(16) if bin(m).count("1") % 2 != o])
    gates.append(f"g t {105 if o else 150} {d} {xs[0]} {xs[1]} {xs[2]} {ids}")
    nxt = list(s)
    for j in range(1, k + 2):
        below = "true" if j == 1 else s[j - 1]
        p = s[j]
        if p is None and below is None:
            nxt[j] = None
        elif below is None:
            nxt[j] = p
        elif p is None and below == "true":
            nxt[j] = d
        elif below == "true":                       # s' = p or d
            o_ = var()
            gates.append(f"g a {-o_} {-p} {-d} " + add([-p, o_], [-d, o_], [-o_, p, d]))
            nxt[j] = o_
        elif p is None:                             # s' = d and q
            o_ = var()
            gates.append(f"g a {o_} {d} {below} " + add([o_, -d, -below], [-o_, d], [-o_, below]))
            nxt[j] = o_
        else:                                       # the table gate s' = p or (d and q): table over (p, d, q)
            o_ = var()
            gates.append(f"g t 234 {o_} {p} {d} {below} " + add([-p, o_], [-d, -below, o_], [-o_, p, d], [-o_, p, below]))
            nxt[j] = o_
    s = nxt
test = add([-s[k + 1]])
print(f"c parity with noise: 12 equations over 8 bits, at most {k} disagreements: " + ("unsatisfiable" if k < 2 else "satisfiable"))
print(f"p cnf {nv[0]} {len(cls)}")
for c in cls:
    print(" ".join(map(str, c)), 0)
if esim:
    with open(esim, "w") as f:
        f.write("c written by make_mdp.py from the construction of the circuit\n")
        f.write(f"esim 1 {nv[0]} 8 0 {len(gates)} 1\n")
        f.write("i 1 2 3 4 5 6 7 8\n")
        f.write("".join(g + "\n" for g in gates))
        f.write(f"t {test}\n")

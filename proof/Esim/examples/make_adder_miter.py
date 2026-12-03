#!/usr/bin/env python3
"""The CNF of a miter of two N-bit adders, and an ESIM certificate for it
written from the construction, for the ESIM examples.

  make_adder_miter.py N [bug] [pin=K] [esim=FILE] > miter.cnf

Adder A is ripple-carry with carry = (a and b) or (c and (a xor b)); adder B
uses carry = (a and b) or (a and c) or (b and c).  Corresponding sum bits are
compared with XOR gates, the differences are OR-ed, and a unit clause asks
for a difference.  The two adders agree, so the formula is unsatisfiable.

bug     adder B drops one product from its last carry: satisfiable.
pin=K   unit clauses fix the first operand to the number K.
esim=F  write to F the certificate that reads the circuit as it was built:
        the operands are the inputs (the pinned ones are constants), every
        gate is a gate, and the final unit clause is the one test clause.  For the
        formula with the bug the certificate is well formed and false: the
        checker finds a pattern that passes.

Every gate has two inputs: XOR as four clauses, AND and OR as three."""
import sys
n = int(sys.argv[1]); opts = sys.argv[2:]
bug = "bug" in opts
pin = next((int(o[4:]) for o in opts if o.startswith("pin=")), None)
esim = next((o[5:] for o in opts if o.startswith("esim=")), None)
cls = []; gates = []; nv = [0]
def var():
    nv[0] += 1; return nv[0]
def add(*cs):
    first = len(cls) + 1; cls.extend(list(c) for c in cs); return list(range(first, len(cls) + 1))
def xor(a, b):
    o = var(); ids = add([-o, a, b], [o, -a, b], [o, a, -b], [-o, -a, -b])
    gates.append(f"g x 0 {o} {a} {b} " + " ".join(map(str, ids))); return o
def and_(a, b):
    o = var(); ids = add([o, -a, -b], [-o, a], [-o, b])
    gates.append(f"g a {o} {a} {b} " + " ".join(map(str, ids))); return o
def or_(a, b):       # o = a or b, that is: not o = (not a) and (not b)
    o = var(); ids = add([-o, a, b], [o, -a], [o, -b])
    gates.append(f"g a {-o} {-a} {-b} " + " ".join(map(str, ids))); return o
A = [var() for _ in range(n)]; B = [var() for _ in range(n)]
def adder(kind):
    outs = []; c = None
    for i in range(n):
        t = xor(A[i], B[i])
        outs.append(t if c is None else xor(t, c))
        g = and_(A[i], B[i])
        if c is None:
            c = g
        elif kind == 0:
            c = or_(g, and_(c, t))
        else:
            ac, bc = and_(A[i], c), and_(B[i], c)
            c = or_(g, ac) if (bug and i == n - 1) else or_(or_(g, ac), bc)
    return outs + [c]
sa, sb = adder(0), adder(1)
diff = None
for x, y in zip(sa, sb):
    d = xor(x, y)
    diff = d if diff is None else or_(diff, d)
consts = []
if pin is not None:
    for i in range(n):
        l = A[i] if (pin >> i) & 1 else -A[i]
        consts.append(f"k {l} {add([l])[0]}")
test = add([diff])[0]
what = "satisfiable" if bug else "unsatisfiable"
print(f"c miter of two {n}-bit adders" + (", one with a bug" if bug else "") + (f", first operand {pin}" if pin is not None else "") + f": {what}")
print(f"p cnf {nv[0]} {len(cls)}")
for c in cls: print(" ".join(map(str, c)), 0)
if esim:
    inputs = (B if pin is not None else A + B)
    with open(esim, "w") as f:
        f.write(f"c written by make_adder_miter.py from the construction of the circuit\n")
        f.write(f"esim 1 {nv[0]} {len(inputs)} {len(consts)} {len(gates)} 1\n")
        f.write("".join(k + "\n" for k in consts))
        f.write("i " + " ".join(map(str, inputs)) + "\n")
        f.write("".join(g + "\n" for g in gates))
        f.write(f"t {test}\n")

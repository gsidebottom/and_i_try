#!/usr/bin/env python3
"""LINP certificate -> VeriPB proof, for formulas whose field variables are
one-hot with their at-most-one clauses present.

  linp2pbp.py FORMULA.cnf CERT.linp > PROOF.pbp ;  veripb --cnf FORMULA.cnf PROOF.pbp

The construction (cutting planes with reification, after Gocht and Nordstrom's
parity proofs, with p in place of 2).  For an equation sum c_i X_i = b (mod p)
let S = sum over terms i and values a of ((c_i a) mod p) [X_i = a], an integer
linear form in the formula's literals.

1. Fresh h_t <-> S >= b + p t, t = 1..T: the unary digits of (S - b) / p.
2. Fresh zG <-> S - p sum h_t >= b, zL <-> S - p sum h_t <= b, z <-> zG and zL.
3. The unit clause z, by cases over the tuples of values: a tuple that
   violates the equation is forbidden by a clause of the formula; for one that
   satisfies it, unit propagation fixes S, the h_t, zG, zL and z.  Each node
   of the case tree is one reverse-unit-propagation step on a clause.
4. From z: S - p sum h_t = b, as two inequalities.
5. The multiplied equalities sum to p(...) = B with B not divisible by p;
   dividing the >= half by p rounds up, and adding p times it to the <= half
   leaves 0 >= 1.
"""
import sys, itertools

def read_cnf(path):
    cls, cur = [], []
    for line in open(path):
        if line.startswith("%"): break
        if not line.strip() or line[0] in "cp": continue
        for x in map(int, line.split()):
            if x == 0: cls.append(cur); cur = []
            else: cur.append(x)
    return cls

def read_linp(path):
    lines = [l.split() for l in open(path) if l.strip() and not l.startswith("c")]
    assert lines[0][:2] == ["linp", "1"]
    p = int(lines[0][2]); vars_, eqs = [], []
    for w in lines[1:]:
        if w[0] == "v":
            vars_.append((int(w[1]), [int(x) for x in w[2:]]))
        else:
            m, rhs, k = int(w[1]), int(w[2]), int(w[3])
            terms = [(int(w[4 + 2 * i]) - 1, int(w[5 + 2 * i])) for i in range(k)]
            eqs.append((m % p, rhs % p, terms))
    return p, vars_, eqs

L = lambda l: f"x{l}" if l > 0 else f"~x{-l}"
N = lambda l: L(-l)

def main():
    cls = read_cnf(sys.argv[1]); p, vars_, eqs = read_linp(sys.argv[2])
    nvars = max(abs(l) for c in cls for l in c)
    binary = {frozenset(c) for c in cls if len(c) == 2}
    for alo, lits in vars_:
        if alo == 0:
            # a Boolean variable as the pair (not v, v): exactly one is true by itself
            assert p == 2 and lits[0] == -lits[1], "a complementary pair is exactly-one only modulo 2"
            continue
        for a, b in itertools.combinations(lits, 2):
            assert frozenset((-a, -b)) in binary, "an at-most-one clause is missing"
    out = []; ident = [len(cls)]; fresh = [nvars]
    def rule(s): out.append(s); ident[0] += 1; return ident[0]
    def new(): fresh[0] += 1; return fresh[0]
    out.append("pseudo-Boolean proof version 3.0")
    out.append(f"f {len(cls)};")
    def lin(pairs): return " ".join(f"+{w} {l}" for w, l in pairs)
    def tree(scope, sat, z, prefix):
        """The clause (z or not prefix), bottom-up; the root is the unit z."""
        j = len(prefix)
        if j == len(scope):
            if not sat(prefix): return            # a clause of the formula forbids it
        else:
            for a in range(p): tree(scope, sat, z, prefix + [a])
        body = ([(1, L(z))] if z else []) + [(1, N(vars_[x][1][a])) for x, a in zip(scope, prefix)]
        return rule(f"rup {lin(body)} >= 1 ;")
    geqs, leqs = [], []
    for m, b, terms in eqs:
        scope = [x for x, _ in terms]
        assert len(set(scope)) == len(scope)
        wt = [[(c * a) % p for a in range(p)] for _, c in terms]
        pos = [(wt[i][a], L(vars_[x][1][a])) for i, (x, _) in enumerate(terms) for a in range(p) if wt[i][a]]
        neg = [(wt[i][a], N(vars_[x][1][a])) for i, (x, _) in enumerate(terms) for a in range(p) if wt[i][a]]
        W = sum(w for w, _ in pos); smax = sum(max(r) for r in wt)
        sat = lambda t: sum(wt[i][a] for i, a in enumerate(t)) % p == b
        if W == 0:
            if b == 0: continue
            tree(scope, sat, None, [])                # every tuple is forbidden: the empty clause
            geqs = None; break
        T = (smax - b) // p
        hs = [new() for _ in range(T)]
        for t, h in enumerate(hs, 1):
            th = b + p * t
            rule(f"red +{th} ~x{h} {lin(pos)} >= {th} : x{h} -> 0 ;")
            rule(f"red +{W - th + 1} x{h} {lin(neg)} >= {W - th + 1} : x{h} -> 1 ;")
        up = pos + [(p, f"~x{h}") for h in hs]    # S + p sum ~h  (S - p sum h, shifted by pT)
        dn = neg + [(p, f"x{h}") for h in hs]     # W - S + p sum h
        G, Lr = b + p * T, W - b
        z = new(); zs = []
        if G > 0:
            zg = new(); zs.append(zg)
            g1 = rule(f"red +{G} ~x{zg} {lin(up)} >= {G} : x{zg} -> 0 ;")
            rule(f"red +{W - b + 1} x{zg} {lin(dn)} >= {W - b + 1} : x{zg} -> 1 ;")
        if Lr > 0:
            zl = new(); zs.append(zl)
            l1 = rule(f"red +{Lr} ~x{zl} {lin(dn)} >= {Lr} : x{zl} -> 0 ;")
            rule(f"red +{G + 1} x{zl} {lin(up)} >= {G + 1} : x{zl} -> 1 ;")
        imp = {q: rule(f"red +1 ~x{z} +1 x{q} >= 1 : x{z} -> 0 ;") for q in zs}
        rule(f"red +1 x{z} {lin((1, f'~x{q}') for q in zs)} >= 1 : x{z} -> 1 ;")
        zid = tree(scope, sat, z, [])
        axioms = lambda pairs: " ".join(f"{l} {w} *" + (" +" if i else "") for i, (w, l) in enumerate(pairs))
        if G > 0:
            u = rule(f"pol {imp[zg]} {zid} + ;")
            geq = rule(f"pol {g1} {u} {G} * + ;")
        else:
            geq = rule(f"pol {axioms(up)} ;")
        if Lr > 0:
            u = rule(f"pol {imp[zl]} {zid} + ;")
            leq = rule(f"pol {l1} {u} {Lr} * + ;")
        else:
            leq = rule(f"pol {axioms(dn)} ;")
        geqs.append((geq, m)); leqs.append((leq, m))
    if geqs is not None:
        comb = lambda xs: " ".join(f"{i} {m} *" + (" +" if n else "") for n, (i, m) in enumerate(xs))
        gs = rule(f"pol {comb(geqs)} ;"); ls = rule(f"pol {comb(leqs)} ;")
        rule(f"pol {gs} {p} d {p} * {ls} + ;")
        rule("rup >= 1 ;")
    out += ["output NONE;", "conclusion UNSAT : -1;", "end pseudo-Boolean proof;"]
    print("\n".join(out))

main()

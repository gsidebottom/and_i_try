#!/usr/bin/env python3
"""A miter of two forms of a and majority(b, c, d), for the ESIM examples.

  make_maj_miter.py [bug] > miter.cnf

The first form is one table gate on five variables, the clauses the datapath
equivalence instances of the SAT Competition use for a gate of four inputs:
(-x | a), (-x | b | c), (-x | b | d), (-x | c | d), (x | -a | -b | -c),
(x | -a | -b | -d), (x | -a | -c | -d).  The second is a majority gate m and
an AND gate y = a and m.  A unit clause asks for x xor y.  The two agree, so
the formula is unsatisfiable; with `bug` the second form is a or m, and it
is satisfiable."""
import sys
bug = "bug" in sys.argv[1:]
a, b, c, d, x, m, y, o = range(1, 9)
cls = [[-x, a], [-x, b, c], [-x, b, d], [-x, c, d], [x, -a, -b, -c], [x, -a, -b, -d], [x, -a, -c, -d],
       [-b, -c, m], [-b, -d, m], [-c, -d, m], [b, c, -m], [b, d, -m], [c, d, -m]]
cls += [[-y, a, m], [y, -a], [y, -m]] if bug else [[y, -a, -m], [-y, a], [-y, m]]
cls += [[-o, x, y], [o, -x, y], [o, x, -y], [-o, -x, -y], [o]]
print("c a and majority(b, c, d), as one table gate and as majority then and" + (", with a bug: satisfiable" if bug else ": unsatisfiable"))
print(f"p cnf 8 {len(cls)}")
for cl in cls:
    print(" ".join(map(str, cl)), 0)

#!/usr/bin/env python3
# Copyright (c) 2026 Greg Sidebottom. Released under Apache 2.0.
"""The worked examples of doc/hydra_star_satsuma_solver.tex, section 3.2.

Writes five small formulas to doc/hydra_star_satsuma_solver_examples/, runs
hydra_star_satsuma on each with only the sim tactic on, and runs both ESIM
checkers on each certificate.  The report quotes this output: the gates,
inputs and constraints the tactic reads, the model or the certificate, and
the checkers' verdicts.

  python3 doc/hydra_star_satsuma_solver_examples.py

Needs target/release/hydra_star_satsuma (cargo build --release),
proof/.lake/build/bin/esim_check (cd proof && lake build esim_check) and
verus/target/release/esim_check_rs (sh verus/build.sh).  Exits 1 when an
answer or a verdict is not the expected one.
"""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "doc" / "hydra_star_satsuma_solver_examples"
SOLVER = ROOT / "target" / "release" / "hydra_star_satsuma"
CHECKERS = [ROOT / "proof" / ".lake" / "build" / "bin" / "esim_check",
            ROOT / "verus" / "target" / "release" / "esim_check_rs"]


def and2(o, a, b):
    """o = a and b; with every sign flipped it is an OR."""
    return [[o, -a, -b], [-o, a], [-o, b]]


def or2(o, a, b):
    return and2(-o, -a, -b)


def xor2(o, a, b):
    """o = a xor b: the clauses forbid the assignments with o xor a xor b = 1."""
    return [[-o, a, b], [o, -a, b], [o, a, -b], [-o, -a, -b]]


def miter(bug):
    """x = (a and b) or (a and c) against y = a and (b or c), asked to differ.
    With the bug the second circuit computes a and (b and c)."""
    a, b, c, p, q, x, r, y, d = range(1, 10)
    return 9, (and2(p, a, b) + and2(q, a, c) + or2(x, p, q)
               + (and2(r, b, c) if bug else or2(r, b, c)) + and2(y, a, r)
               + xor2(d, x, y) + [[d]])


def cell():
    """z = w and (not u or v) written as four clauses, one function of three
    variables and no AND/OR gate, against the same function as two gates.
    The four clauses are those of a counter cell of mdp-32-12-unsat."""
    u, v, w, z, t, z2, m = range(1, 8)
    return 7, ([[-u, v, -z], [w, -z], [u, -w, z], [-v, -w, z]]
               + or2(t, -u, v) + and2(z2, w, t) + xor2(m, z, z2) + [[m]])


def pinned(units):
    """t = a xor b, u = t and c, m = u xor c, with t and m pinned true by
    unit clauses: where a xor b = 1, u is c, so m cannot be 1.  Unit
    propagation fixes only t and m.  Without the unit clauses the formula
    shows the gates as written."""
    a, b, c, t, u, m = range(1, 7)
    return 6, xor2(t, a, b) + and2(u, t, c) + xor2(m, u, c) + ([[t], [m]] if units else [])


EXAMPLES = [("miter", miter(False), "UNSATISFIABLE"), ("miter_bug", miter(True), "SATISFIABLE"),
            ("cell", cell(), "UNSATISFIABLE"), ("pinned", pinned(True), "UNSATISFIABLE"),
            ("pinned_no_units", pinned(False), "SATISFIABLE")]


def main():
    OUT.mkdir(exist_ok=True)
    ok = True
    for name, (nv, clauses), expected in EXAMPLES:
        cnf, cert = OUT / f"{name}.cnf", OUT / f"{name}.esim"
        cnf.write_text(f"p cnf {nv} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
        cert.unlink(missing_ok=True)
        r = subprocess.run([str(SOLVER), "--sim", "--proof", str(cert), "-t", "60"], stdin=cnf.open(),
                           capture_output=True, text=True, timeout=120)
        print(f"== {name}: {nv} variables, {len(clauses)} clauses")
        for line in r.stderr.splitlines():
            if "hydra_star_satsuma: sim:" in line or "proof-format" in line:
                print("  " + line.replace(str(OUT) + "/", ""))
        answer = [line for line in r.stdout.splitlines() if line.startswith("s ")]
        print("  " + "\n  ".join(r.stdout.splitlines()))
        if answer != [f"s {expected}"]:
            print(f"  UNEXPECTED: wanted s {expected}")
            ok = False
        if expected == "UNSATISFIABLE":
            print("  -- " + cert.name)
            print("  " + "\n  ".join(cert.read_text().splitlines()))
            for checker in CHECKERS:
                v = subprocess.run([str(checker), str(cnf), str(cert)], capture_output=True, text=True, timeout=120)
                verdict = (v.stdout.splitlines() or ["no output"])[-1]
                print(f"  {checker.name}: {verdict}")
                ok = ok and verdict == "s VERIFIED UNSAT"
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()

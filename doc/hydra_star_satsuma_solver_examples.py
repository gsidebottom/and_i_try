#!/usr/bin/env python3
# Copyright (c) 2026 Greg Sidebottom. Released under Apache 2.0.
"""The worked examples of doc/hydra_star_satsuma_solver.tex, section 3.2.

Writes seven small formulas to doc/hydra_star_satsuma_solver_examples/, runs
hydra_star_satsuma on each with only the sim tactic on, and runs both ESIM
checkers on each certificate.  The report quotes this output: the gates,
inputs and constraints the tactic reads, the model or the certificate, and
the checkers' verdicts.

It then writes variants of those certificates and runs both checkers on
each: the same certificates with every gate as a `g 4` line and with their
lines rearranged, which must verify, and certificates that each break one
rule of the format, which must be rejected.  Last, it checks that every
certificate line the section quotes starts a line of a certificate here.

  python3 doc/hydra_star_satsuma_solver_examples.py

Needs target/release/hydra_star_satsuma (cargo build --release),
proof/.lake/build/bin/esim_check (cd proof && lake build esim_check) and
verus/target/release/esim_check_rs (sh verus/build.sh).  Exits 1 when an
answer or a verdict is not the expected one.
"""
import re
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


def xnor2(o, a, b):
    """o = not (a xor b): o is true where a and b are equal."""
    return [[o, a, b], [o, -a, -b], [-o, a, -b], [-o, -a, b]]


def miter(bug, closed=False):
    """x = (a and b) or (a and c) against y = a and (b or c), asked to differ.
    With the bug the second circuit computes a and (b and c), and the two
    differ on the patterns a b c = 1 1 0 and 1 0 1.  Closed: two more clauses,
    each false on one of those two patterns, so that no model is left."""
    a, b, c, p, q, x, r, y, d = range(1, 10)
    return 9, (and2(p, a, b) + and2(q, a, c) + or2(x, p, q)
               + (and2(r, b, c) if bug else or2(r, b, c)) + and2(y, a, r)
               + xor2(d, x, y) + [[d]] + ([[-a, -b, c], [-a, b, -c]] if closed else []))


def tablegate():
    """z = w and (not u or v) written as four clauses, one function of three
    variables and no AND/OR gate, against the same function as two gates,
    t = not u or v and y = w and t.  The four clauses are those of a gate of
    mdp-32-12-unsat's counter.  The two are compared by e = not (z xor y),
    asked to be false: the certificate has a constant that is false and an
    XOR gate with k = 1.  The report names the variables as here."""
    u, v, w, z, t, y, e = range(1, 8)
    return 7, ([[-u, v, -z], [w, -z], [u, -w, z], [-v, -w, z]]
               + or2(t, -u, v) + and2(y, w, t) + xnor2(e, z, y) + [[-e]])


def maj():
    """x = a and majority(b, c, d) written as seven clauses, one function of
    four arguments, against the same function as a majority gate and an AND
    gate (the formula of sim.rs's test table_gates_of_five_variables)."""
    a, b, c, d, x, m, y, o = range(1, 9)
    return 8, ([[-x, a], [-x, b, c], [-x, b, d], [-x, c, d], [x, -a, -b, -c], [x, -a, -b, -d], [x, -a, -c, -d],
                [-b, -c, m], [-b, -d, m], [-c, -d, m], [b, c, -m], [b, d, -m], [c, d, -m]]
               + and2(y, a, m) + xor2(o, x, y) + [[o]])


def pinned(units):
    """t = a xor b, u = t and c, m = u xor c, with t and m pinned true by
    unit clauses: where a xor b = 1, u is c, so m cannot be 1.  Unit
    propagation fixes only t and m.  Without the unit clauses the formula
    shows the gates as written."""
    a, b, c, t, u, m = range(1, 7)
    return 6, xor2(t, a, b) + and2(u, t, c) + xor2(m, u, c) + ([[t], [m]] if units else [])


EXAMPLES = [("miter", miter(False), "UNSATISFIABLE"), ("miter_bug", miter(True), "SATISFIABLE"),
            ("miter_bug_closed", miter(True, closed=True), "UNSATISFIABLE"),
            ("tablegate", tablegate(), "UNSATISFIABLE"), ("maj", maj(), "UNSATISFIABLE"),
            ("pinned", pinned(True), "UNSATISFIABLE"), ("pinned_no_units", pinned(False), "SATISFIABLE")]


def table2(f):
    """The table of a function of two arguments as a function of four that
    ignores the last two: entry x + 2y + 4z + 8w is f(x, y)."""
    return sum(1 << k for k in range(16) if f(k & 1, k >> 1 & 1))


def long_form(line):
    """A gate line as a `g 4` line, as both checkers' readers expand it: the
    table over four arguments, the unused arguments repeating the first."""
    w = line.split()
    if w[:1] != ["g"] or w[1] == "4":
        return line
    if w[1] == "3":
        t, (o, a, b, c), cls = int(w[2]), w[3:7], w[7:]
        return " ".join(["g", "4", str(t + 256 * t), o, a, b, c, a] + cls)
    if w[1] == "x":
        k, (o, a, b), cls = int(w[2]), w[3:6], w[6:]
        return " ".join(["g", "4", str(table2(lambda x, y: x ^ y ^ k)), o, a, b, a, a] + cls)
    if w[1] == "b":
        k, (o, a), cls = int(w[2]), w[3:5], w[5:]
        return " ".join(["g", "4", str(table2(lambda x, y: x ^ k)), o, a, a, a, a] + cls)
    o, a, b = map(int, w[2:5])  # g a: out = a and b, as literals
    t = table2(lambda x, y: ((x ^ (a < 0)) & (y ^ (b < 0))) ^ (o < 0))
    return " ".join(["g", "4", str(t)] + [str(abs(v)) for v in (o, a, b, a, a)] + w[5:])


def edited(text, *pairs):
    """`text` with each `old` of the (old, new) pairs, which occurs once, replaced."""
    for old, new in pairs:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


def verdicts(cnf, cert):
    """What each checker says of the certificate: its last line and its exit status."""
    out = []
    for checker in CHECKERS:
        v = subprocess.run([str(checker), str(cnf), str(cert)], capture_output=True, text=True, timeout=120)
        out.append((checker.name, ((v.stdout + v.stderr).splitlines() or ["no output"])[-1], v.returncode))
    return out


def expect(cnf, cert, last, status):
    """Print both verdicts; true when each is the line `last` with exit `status`."""
    ok = True
    for name, line, rc in verdicts(cnf, cert):
        print(f"  {name}: {line} (exit {rc})")
        ok = ok and line == last and rc == status
    if not ok:
        print(f"  UNEXPECTED: wanted `{last}`, exit {status}")
    return ok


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
            ok = expect(cnf, cert, "s VERIFIED UNSAT", 0) and ok

    print("\n== every gate as a `g 4` line: the short forms are abbreviations")
    for name, _, expected in EXAMPLES:
        if expected == "UNSATISFIABLE":
            src = (OUT / f"{name}.esim").read_text().splitlines()
            cert = OUT / f"{name}_long.esim"
            cert.write_text("\n".join(long_form(line) for line in src) + "\n")
            print("  -- " + cert.name)
            for a, b in zip(src, cert.read_text().splitlines()):
                if a != b:
                    print(f"  {a:28} is  {b}")
            ok = expect(OUT / f"{name}.cnf", cert, "s VERIFIED UNSAT", 0) and ok

    m = (OUT / "miter.esim").read_text()
    print("\n== the certificate of miter with a comment, the kinds of line mixed and the inputs on two lines")
    cert = OUT / "miter_rearranged.esim"
    lines = m.splitlines()
    assert lines[1] == "k 9 20" and lines[2] == "i 1 2 3" and lines[-1] == "t 20"
    cert.write_text("\n".join(["c the certificate of miter, rearranged", lines[0], "t 20", "i 1", lines[3], "",
                               "i 2 3"] + lines[4:-1] + ["k 9 20"]) + "\n")
    print("  " + "\n  ".join(cert.read_text().splitlines()))
    ok = expect(OUT / "miter.cnf", cert, "s VERIFIED UNSAT", 0) and ok

    print("\n== certificates that break one rule each: both checkers must reject them")
    head = "esim 2 9 3 1 6 1"
    rejected = [
        ("miter_wrong_function", "miter", "the gate of d with the wrong function",
         edited(m, ("g x 0 9 6 8", "g x 1 9 6 8"))),
        ("miter_borrowed_clauses", "miter", "the gate of p citing the clauses of q",
         edited(m, ("g a 4 1 2 1 2 3", "g a 4 1 2 4 5 6"))),
        ("miter_missing_input", "miter", "c is not an input, so the gate of q reads a variable with no value",
         edited(m, (head, "esim 2 9 2 1 6 1"), ("i 1 2 3", "i 1 2"))),
        ("miter_gate_too_early", "miter", "the gate of x before the gates of its arguments p and q",
         edited(m, ("g a 4 1 2 1 2 3\ng a 5 1 3 4 5 6\ng a -6 -4 -5 7 8 9\n",
                    "g a -6 -4 -5 7 8 9\ng a 4 1 2 1 2 3\ng a 5 1 3 4 5 6\n"))),
        ("miter_unforced_constant", "miter", "a made a constant by clause 2, whose other literal is not false",
         edited(m, (head, "esim 2 9 3 2 6 1"), ("k 9 20\n", "k 9 20\nk 1 2\n"))),
        ("miter_no_test", "miter", "no test clause",
         edited(m, (head, "esim 2 9 3 1 6 0"), ("t 20\n", ""))),
        ("miter_true_test", "miter", "the test clause 1, which pattern 0 satisfies",
         edited(m, ("t 20", "t 1"))),
        ("miter", "miter_bug", "the certificate of miter for the formula miter_bug", None),
        ("miter_bug_own", "miter_bug", "the solver's lines for miter_bug_closed without the two added test clauses",
         edited((OUT / "miter_bug_closed.esim").read_text(), ("esim 2 9 3 1 6 3", head), ("t 20 21 22", "t 20"))),
    ]
    for name, formula, what, text in rejected:
        cert = OUT / f"{name}.esim"
        if text is not None:  # None: the certificate the solver wrote
            cert.write_text(text)
        print(f"  -- {cert.name} on {formula}.cnf: {what}")
        ok = expect(OUT / f"{formula}.cnf", cert, "s NOT VERIFIED", 1) and ok

    print("\n== a certificate the readers cannot read is an error, exit status 2")
    cert = OUT / "miter_bad_count.esim"
    cert.write_text(edited(m, ("i 1 2 3", "i 1 2")))
    print(f"  -- {cert.name} on miter.cnf: the header says 3 inputs and the lines name 2")
    ok = expect(OUT / "miter.cnf", cert, "certificate: the header's counts do not match the lines", 2) and ok

    print("\n== the certificate lines section 3.2 quotes, against the certificates here")
    tex = (ROOT / "doc" / "hydra_star_satsuma_solver.tex").read_text()
    sec = tex[tex.index("\\subsection{sim}"):tex.index("\\section{Certificates}")]
    have = {line.strip() for f in OUT.glob("*.esim") for line in f.read_text().splitlines()}
    line = r"(?:esim 2 \d|k -?\d|i \d|g [axb34] -?\d|t \d)[-0-9 ]*"
    quoted = re.findall(r"\\texttt\{(" + line + r")\}", sec) + re.findall(r"\{(" + line + r")\};", sec)
    absent = [q for q in quoted if not any(h == q or h.startswith(q + " ") for h in have)]
    print(f"  {len(quoted)} lines quoted; not the start of a line of any certificate: {absent}")
    sys.exit(0 if ok and not absent else 1)


if __name__ == "__main__":
    main()

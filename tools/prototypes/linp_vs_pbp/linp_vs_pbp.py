#!/usr/bin/env python3
"""The check cost of linmod's two certificates: LINP against VeriPB.

    linp_vs_pbp.py run OUTDIR [--only NAME,...] [--solver S] [--veripb V]
                   [--linp-rs R] [--linp-lean L] > RESULTS.jsonl
    linp_vs_pbp.py table RESULTS.jsonl

`run` makes each random inconsistent system in SYSTEMS: one-hot variables,
one clause per violating tuple of each equation, and in the first three
systems the pairwise at-most-one clauses, as in the 2026 linear-equations
family.  hydra_star_satsuma --linmod solves it twice, writing a VeriPB proof
and a LINP certificate into OUTDIR.  veripb checks the proof; the Rust LINP
checker (verified with Verus) and the Lean LINP checker check the
certificate.  Three rounds, the checkers interleaved, each check under
/usr/bin/time -l, which on macOS reports instructions retired and the peak
memory footprint.  The first output line names the checkers with their
sha256; then one JSON line per system with the sizes, the number of
equations in the refutation, and per checker whether every round verified,
the least CPU time and instructions, and the largest footprint and RSS.

A system whose solve takes over 600 s is skipped.  On 5 December 2026 a
system of 5,000 variables with four terms an equation took linmod over 8
minutes, so the list stops at 2,000 variables.  Beside timed work, run it
under taskpolicy -b and compare instructions and memory: there the CPU
times depend on the speed the efficiency cores run at.

`table` prints RESULTS.jsonl as one line per system.
"""
import argparse
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]

# (name, modulus p, terms per equation k, variables n, at-most-one clauses)
SYSTEMS = [
    ("comp-gf3-k4-n400", 3, 4, 400, True),
    ("comp-gf3-k4-n2000", 3, 4, 2000, True),
    ("comp-gf3-k4-n1000", 3, 4, 1000, True),
    ("gf3-k4-n2000", 3, 4, 2000, False),
    ("gf5-k3-n2000", 5, 3, 2000, False),
    ("gf7-k3-n2000", 7, 3, 2000, False),
    ("gf11-k3-n1000", 11, 3, 1000, False),
    ("gf11-k2-n2000", 11, 2, 2000, False),
]

CHECKERS = ("veripb", "linp_check_rs", "linp_check")
VERDICT = {"veripb": "s VERIFIED UNSATISFIABLE", "linp_check_rs": "s VERIFIED UNSAT", "linp_check": "s VERIFIED UNSAT"}
TIME_FIELDS = {"maximum resident set size": "rss", "instructions retired": "instr",
               "cycles elapsed": "cycles", "peak memory footprint": "footprint"}


def cnf_text(p, k, n, amo, seed):
    """n + n/20 random equations of k terms over GF(p), coefficients 1..p-1."""
    rng = random.Random(seed)
    var = lambda x, a: x * p + a + 1
    cls = []
    for x in range(n):
        cls.append([var(x, a) for a in range(p)])
        if amo:
            cls += [[-var(x, a), -var(x, b)] for a in range(p) for b in range(a + 1, p)]
    for _ in range(n + n // 20):
        xs = rng.sample(range(n), k)
        cs = [rng.randrange(1, p) for _ in xs]
        b = rng.randrange(p)
        for code in range(p ** k):
            d = [(code // p ** (k - 1 - i)) % p for i in range(k)]
            if sum(c * a for c, a in zip(cs, d)) % p != b:
                cls.append([-var(x, a) for x, a in zip(xs, d)])
    return f"p cnf {n * p} {len(cls)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cls)


def timed(name, cmd):
    r = subprocess.run(["/usr/bin/time", "-l"] + cmd, capture_output=True, text=True, timeout=900)
    m = re.search(r"([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys", r.stderr)
    out = {"ok": VERDICT[name] in r.stdout + r.stderr, "real": float(m.group(1)),
           "cpu": float(m.group(2)) + float(m.group(3))}
    for line in r.stderr.splitlines():
        for k, v in TIME_FIELDS.items():
            if line.strip().endswith(k):
                out[v] = int(line.split()[0])
    return out


def prepare(solver, out, i, name, p, k, n, amo):
    """The system's files, made unless they exist; None when five seeds give
    no inconsistent system or a solve runs over 600 s."""
    f, pbp, linp = out / f"{name}.cnf", out / f"{name}.pbp", out / f"{name}.linp"
    if f.exists() and pbp.exists() and linp.exists():
        return f, pbp, linp
    for seed in range(1, 6):
        f.write_text(cnf_text(p, k, n, amo, 7919 * (i + 1) + seed))
        try:
            with open(f) as fin:
                r = subprocess.run([solver, "--linmod", "--stop-at-fallthrough", "-t", "300", "--proof", str(pbp)],
                                   stdin=fin, capture_output=True, text=True, timeout=600)
            if "s UNSATISFIABLE" not in r.stdout:
                continue
            with open(f) as fin:
                subprocess.run([solver, "--linmod", "--linmod-proof", "linp", "--stop-at-fallthrough", "-t", "300",
                                "--proof", str(linp)], stdin=fin, capture_output=True, text=True, timeout=600)
            return f, pbp, linp
        except subprocess.TimeoutExpired:
            return None
    return None


def run(a):
    exe = {"veripb": a.veripb, "linp_check_rs": a.linp_rs, "linp_check": a.linp_lean}
    for c, path in exe.items():
        if not path or not Path(path).exists():
            sys.exit(f"no {c}: {path}")
    out = Path(a.outdir)
    out.mkdir(parents=True, exist_ok=True)
    print(json.dumps({"checkers": {c: {"path": str(path), "sha256": hashlib.sha256(Path(path).read_bytes()).hexdigest()}
                                   for c, path in exe.items()}}), flush=True)
    command = {"veripb": lambda f, pbp, linp: [exe["veripb"], "--cnf", str(f), str(pbp)],
               "linp_check_rs": lambda f, pbp, linp: [exe["linp_check_rs"], str(f), str(linp)],
               "linp_check": lambda f, pbp, linp: [exe["linp_check"], str(f), str(linp)]}
    only = set(a.only.split(",")) if a.only else None
    for i, (name, p, k, n, amo) in enumerate(SYSTEMS):
        if only and name not in only:
            continue
        files = prepare(a.solver, out, i, name, p, k, n, amo)
        if files is None:
            print(json.dumps({"name": name, "skip": "no inconsistent system, or a solve ran over 600 s"}), flush=True)
            continue
        f, pbp, linp = files
        head = linp.read_text().split("\n", 1)[0].split()
        row = {"name": name, "p": p, "k": k, "n": n, "amo": amo,
               "clauses": int(f.read_text().split("\n", 1)[0].split()[3]), "refutation": int(head[4]),
               "cnf_bytes": f.stat().st_size, "pbp_bytes": pbp.stat().st_size, "linp_bytes": linp.stat().st_size}
        runs = {c: [] for c in CHECKERS}
        try:
            for rnd in range(3):
                for c in (CHECKERS if rnd % 2 == 0 else tuple(reversed(CHECKERS))):
                    runs[c].append(timed(c, command[c](f, pbp, linp)))
        except subprocess.TimeoutExpired as e:
            row["timeout"] = str(e.cmd)
        row["checks"] = {c: {"verified": bool(rs) and all(r["ok"] for r in rs),
                             "cpu_min": min((r["cpu"] for r in rs), default=None),
                             "instr_min": min((r.get("instr", 0) for r in rs), default=None),
                             "footprint_max": max((r.get("footprint", 0) for r in rs), default=None),
                             "rss_max": max((r.get("rss", 0) for r in rs), default=None)} for c, rs in runs.items()}
        print(json.dumps(row), flush=True)


def table(a):
    print("%-18s %5s | %8s %8s %8s | %-8s | %-18s | %-20s | %s" % ("system", "eqs", "cnf KB", "pbp KB", "linp KB", "verified",
                                                                 "CPU s veripb/rs/lean", "instructions M", "footprint MB"))
    for line in open(a.results):
        r = json.loads(line)
        if "checks" not in r:
            if "skip" in r:
                print("%-18s skipped: %s" % (r["name"], r["skip"]))
            continue
        v, rs, le = (r["checks"][c] for c in CHECKERS)
        ok = "".join("y" if x["verified"] else "n" for x in (v, rs, le))
        print("%-18s %5d | %8d %8d %8d | %-8s | %5.2f %5.2f %5.2f | %6d %5d %6d | %6.1f %5.1f %5.1f" % (
            r["name"], r["refutation"], r["cnf_bytes"] // 1000, r["pbp_bytes"] // 1000, r["linp_bytes"] // 1000, ok,
            v["cpu_min"], rs["cpu_min"], le["cpu_min"], v["instr_min"] // 10**6, rs["instr_min"] // 10**6,
            le["instr_min"] // 10**6, v["footprint_max"] / 1e6, rs["footprint_max"] / 1e6, le["footprint_max"] / 1e6))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="mode", required=True)
    r = sub.add_parser("run")
    r.add_argument("outdir")
    r.add_argument("--only", help="comma-separated names from SYSTEMS")
    r.add_argument("--solver", default=str(REPO / "target" / "release" / "hydra_star_satsuma"))
    r.add_argument("--veripb", default=shutil.which("veripb") or os.path.expanduser("~/.cargo/bin/veripb"))
    r.add_argument("--linp-rs", default=str(REPO / "verus" / "target" / "release" / "linp_check_rs"))
    r.add_argument("--linp-lean", default=str(REPO / "proof" / ".lake" / "build" / "bin" / "linp_check"))
    t = sub.add_parser("table")
    t.add_argument("results")
    a = ap.parse_args()
    run(a) if a.mode == "run" else table(a)


if __name__ == "__main__":
    main()

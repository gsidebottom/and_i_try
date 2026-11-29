#!/usr/bin/env python3
"""What the tactics of hydra_star_satsuma make of a benchmark list, without
running the engine: hydra_star_satsuma --stop-at-fallthrough on every
instance, one line of scan.jsonl each.

Every answer is checked outside the solver: a SAT model against every clause
of the file, a LINP or ESIM certificate with its Lean checker (proof/Linp,
proof/Esim), a VeriPB proof with veripb.  The verdict is compared with the status the index
records (the organizers' result); a disagreement is printed and counted.

  star_scan.py INDEX.jsonl OUTDIR [--bin PATH] [--jobs N] [--families a,b]
               [--names a,b] [--timeout S] [--ecores] [--max-mb N]
               [-- extra solver arguments]

--ecores runs the solver and the checkers at background priority (the
efficiency cores on Apple silicon), for scans beside a run that owns the
performance cores.
--max-mb skips instances whose compressed file is larger.
"""
import argparse, json, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import shutil

ROOT = Path(__file__).resolve().parents[2]
STORE = Path("/Users/greg/projects/sat_benchmarks")
VERIPB = shutil.which("veripb") or str(Path.home() / ".cargo" / "bin" / "veripb")

ap = argparse.ArgumentParser()
ap.add_argument("index")
ap.add_argument("outdir")
ap.add_argument("--bin", default=str(ROOT / "target/release/hydra_star_satsuma"))
ap.add_argument("--linp-check", default=str(ROOT / "proof/.lake/build/bin/linp_check"))
ap.add_argument("--esim-check", default=str(ROOT / "proof/.lake/build/bin/esim_check"))
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--families", default="")
ap.add_argument("--names", default="")
ap.add_argument("--timeout", type=int, default=900)
ap.add_argument("--ecores", action="store_true")
ap.add_argument("--max-mb", type=float, default=0)
ap.add_argument("--recheck-mb", type=float, default=200,
                help="recheck SAT models in Python only for CNFs up to this size")
argv = sys.argv[1:]
EXTRA = []
if "--" in argv:
    EXTRA = argv[argv.index("--") + 1:]
    argv = argv[:argv.index("--")]
args = ap.parse_args(argv)

HERE = Path(args.outdir).resolve()
HERE.mkdir(parents=True, exist_ok=True)
# scan with a copy of the solver, so a rebuild during the scan cannot change it
BIN = HERE / "hydra_star_satsuma.scanned"
shutil.copy2(args.bin, BIN)
OUT = HERE / "scan.jsonl"
TMP = HERE / "tmp"
TMP.mkdir(exist_ok=True)

done = set()
if OUT.exists():
    for l in open(OUT):
        try:
            done.add(json.loads(l)["hash"])
        except (ValueError, KeyError):
            pass


def model_ok(cnf, out_text):
    """Every clause of the file has a literal of the printed model."""
    model = set()
    for l in out_text.splitlines():
        if l.startswith("v "):
            model.update(int(x) for x in l.split()[1:] if x != "0")
    with open(cnf) as f:
        for l in f:
            if not l.strip() or l[0] in "cp":
                continue
            if l[0] == "%":
                break
            if not any(int(x) in model for x in l.split()[:-1]):
                return False
    return True


def one(rec):
    h = rec["hash"]
    name = rec["filename"].replace(".cnf.xz", "")
    xz = next(iter(sorted(STORE.glob(f"{h}-*.cnf.xz"))), None)
    out = dict(hash=h, name=name, family=rec.get("family"), status=rec.get("status"))
    if xz is None:
        out["outcome"] = "missing"
        return out
    out["xz_mb"] = round(xz.stat().st_size / 1e6, 2)
    if args.max_mb and out["xz_mb"] > args.max_mb:
        out["outcome"] = "skipped (size)"
        return out
    cnf, proof = TMP / f"{h}.cnf", TMP / f"{h}.proof"
    with open(cnf, "wb") as f:
        subprocess.run(["xz", "-dc", str(xz)], stdout=f, check=False)
    out["cnf_mb"] = round(cnf.stat().st_size / 1e6, 2)
    bg = ["taskpolicy", "-b"] if args.ecores else []
    cmd = bg + [
        str(BIN), "-t", str(args.timeout), "--stop-at-fallthrough", "--no-verify",
        "--proof", str(proof)] + EXTRA
    t0 = time.time()
    try:
        p = subprocess.run(cmd, stdin=open(cnf, "rb"), capture_output=True, text=True,
                           timeout=args.timeout + 300)
        err, so = p.stderr, p.stdout
    except subprocess.TimeoutExpired:
        err, so = "", ""
        out["outcome"] = "scan timeout"
    out["wall_s"] = round(time.time() - t0, 3)
    m = re.search(r"profile: .*\(([0-9.]+)ms\)", err)
    if m:
        out["profile_ms"] = float(m.group(1))
    m = re.search(r"engine hand-off at ([0-9.]+)ms", err)
    if m:
        out["handoff_ms"] = float(m.group(1))
    for tac, ms in re.findall(r": (linmod|sim): does not apply \(.*?([0-9.]+)ms\)", err):
        out[f"{tac}_reject_ms"] = float(ms)
    said = re.findall(r"c \S+: ((?:linmod|sim): [^\n]*)", err)
    if said:
        out["tactic_log"] = [x[:300] for x in said]
    prover = re.search(r"prover=(\w+)", err)
    fmt = re.search(r"proof-format=(\w+)", err)
    v = re.search(r"^s (SATISFIABLE|UNSATISFIABLE)", so, re.M)
    if prover and v:
        verdict = "UNSAT" if v.group(1).startswith("UNSAT") else "SAT"
        tm = re.search(r"c (?:UN)?SAT in ([0-9.]+)ms", err)
        out.update(outcome=f"decided by {prover.group(1)}", verdict=verdict,
                   time_s=float(tm.group(1)) / 1000 if tm else None,
                   proof_format=fmt.group(1) if fmt else None)
        note = re.search(r": ((?:linmod|sim): [^\n]*)", err)
        if "XOR system inconsistent" in err or "wrote GN21" in err:
            note = None
        if note:
            out["note"] = note.group(1)[:300]
        if verdict == "SAT":
            if out["cnf_mb"] <= args.recheck_mb:
                out["checked"] = "model ok" if model_ok(cnf, so) else "MODEL WRONG"
            else:
                out["checked"] = "model not rechecked (large)"
        elif out.get("proof_format") == "linp":
            c = subprocess.run(bg + [args.linp_check, str(cnf), str(proof)], capture_output=True, text=True)
            out["checked"] = "linp_check ok" if "s VERIFIED UNSAT" in c.stdout else "LINP REJECTED"
        elif out.get("proof_format") == "esim":
            out["proof_bytes"] = proof.stat().st_size if proof.exists() else 0
            t1 = time.time()
            c = subprocess.run(bg + [args.esim_check, str(cnf), str(proof)], capture_output=True, text=True)
            out["check_s"] = round(time.time() - t1, 2)
            out["checked"] = "esim_check ok" if "s VERIFIED UNSAT" in c.stdout else "ESIM REJECTED"
        elif out.get("proof_format") == "pbp":
            c = subprocess.run(bg + [VERIPB, "--cnf", str(cnf), str(proof)], capture_output=True, text=True)
            out["checked"] = "veripb ok" if "VERIFIED UNSATISFIABLE" in c.stdout else "VERIPB REJECTED"
        else:
            out["checked"] = "no certificate"
        known = (rec.get("status") or "").lower()
        if known in ("sat", "unsat") and known != verdict.lower():
            out["DISAGREES"] = f"index says {known}"
    elif "outcome" not in out:
        out["outcome"] = "hand-off" if "hand-off" in err else "no verdict"
        if "hand-off" not in err:
            out["stderr_tail"] = err[-300:]
    cnf.unlink(missing_ok=True)
    proof.unlink(missing_ok=True)
    return out


recs = [json.loads(l) for l in open(args.index)]
fams = [f for f in args.families.split(",") if f]
names = [n for n in args.names.split(",") if n]
if fams:
    recs = [r for r in recs if any(f in (r.get("family") or "") for f in fams)]
if names:
    recs = [r for r in recs if any(n in r["filename"] for n in names)]
todo = [r for r in recs if r["hash"] not in done]
print(f"{len(recs)} selected, {len(todo)} to scan with {args.bin}", flush=True)
with ThreadPoolExecutor(args.jobs) as ex, open(OUT, "a") as f:
    for r in ex.map(one, todo):
        f.write(json.dumps(r) + "\n")
        f.flush()
        line = f"{r['name'][:52]:52s} {r.get('outcome', '?'):22s} {r.get('verdict', ''):5s}"
        if r.get("time_s") is not None:
            line += f" {r['time_s']:9.3f}s"
        line += f"  {r.get('checked', '')}"
        if "DISAGREES" in r:
            line += f"  *** DISAGREES: {r['DISAGREES']} ***"
        print(line, flush=True)

rows = [json.loads(l) for l in open(OUT)]
rows = [r for r in rows if r["hash"] in {x["hash"] for x in recs}]
decided = [r for r in rows if r.get("verdict")]
bad = [r for r in decided if "DISAGREES" in r or (r.get("checked") or "").isupper()]
print(f"\n{len(rows)} scanned: {len(decided)} decided by a tactic, {len(bad)} wrong or rejected")
by = {}
for r in decided:
    by.setdefault(r["outcome"], []).append(r)
for k in sorted(by):
    ts = sorted(r["time_s"] or 0 for r in by[k])
    print(f"  {k:22s} {len(by[k]):4d}   time {ts[0]:.3f} .. {ts[-1]:.3f} s")
ho = sorted(r["handoff_ms"] for r in rows if r.get("handoff_ms") is not None)
pr = sorted(r["profile_ms"] for r in rows if r.get("profile_ms") is not None)
if ho:
    print(f"  hand-off: median {ho[len(ho) // 2]:.1f} ms, max {ho[-1]:.1f} ms over {len(ho)} instances")
if pr:
    print(f"  profile pass: median {pr[len(pr) // 2]:.2f} ms, max {pr[-1]:.1f} ms")
sys.exit(1 if bad else 0)

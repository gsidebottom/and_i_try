#!/usr/bin/env python3
"""The sim tactic alone on the formulas it sweeps on the scored 2026 list: the 52 instances
of the run main_2026_scored_star_full where its sweep ended at a model or with no pattern
left, and the 3 it left alone as over the work limit.

  sweeps.py unpack                 the formulas, from sat_benchmarks, into WORK/cnf
  sweeps.py run new|old [JOBS [HASH...]]
                                   every sweep to its end, or those whose hash starts with one
                                   of HASH: WORK/out/HASH.{new,old}.{log,esim}
  sweeps.py plan                   the word operations of every sweep without doing it:
                                   WORK/plan.json (the sweep is planned, then stopped at its
                                   first block by a deadline already past)
  sweeps.py report                 the new sweeps against the run: answers, certificates
                                   byte for byte, word operations by family; writes
                                   doc/competition/main_2026_scored_star_full/sim_block_order.json
  sweeps.py ab OUT.json SPEC...    new against old, one at a time.  SPEC is HASH:ROUNDS for
                                   a sweep to its end (cycles, CPU seconds) or
                                   HASH:ROUNDS:SECS for one cut off after SECS seconds on the
                                   clock (patterns per cycle).  A round runs new, then old,
                                   and the round of fewest cycles of each is kept.  Cycles are
                                   what compares: at background priority an efficiency core
                                   runs at one of two clock rates, 2.5 times apart.
  sweeps.py rows OUT.json ROUNDS JOBS ROWS SPEC...
                                   the new sweep with rows of 2^R words for each R of ROWS
                                   (comma-separated), JOBS copies of a run at a time.  SPEC is
                                   HASH for a sweep to its end or HASH:SECS for one cut off.
                                   Reports the sweep's word operations per cycle: its cycles
                                   are the process's less those of a run stopped at its first
                                   block, the mean of the copies, the best of ROUNDS rounds.

  sweeps.py bins OUT.json ROUNDS JOBS OTHER SPEC...
                                   the new sweep of this build against that of OTHER, another
                                   simab binary (one built from a patched sim.rs: the feature
                                   `trial` of Cargo.toml).  Runs and reports as rows does:
                                   word operations per cycle of each, and OTHER's over this
                                   build's.  The two must plan the same word operations.

WORK is ./work beside this file, or the directory given with --work first.  simab is built
with the feature `old` for the commands that run the old sweep (see Cargo.toml).  The script
sets no priority: start it under taskpolicy -b to keep it off the performance cores.
"""
import glob
import json
import lzma
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
STAR = ROOT / "doc" / "competition" / "main_2026_scored_star_full"
BENCH = Path("/Users/greg/projects/sat_benchmarks")
CERTS = BENCH / "runs" / "main_2026_scored_star_full" / "certs"
SIMAB = HERE / "target" / "release" / "simab"

args = sys.argv[1:]
WORK = HERE / "work"
if args[:1] == ["--work"]:
    WORK = Path(args[1]).resolve()
    args = args[2:]
if not args:
    sys.exit(__doc__)


def instances():
    """hash -> (kind, name, the run's line): kind is model, exhausted or declined."""
    out = {}
    for h, e in json.loads((STAR / "sim_lines.json").read_text())["instances"].items():
        ln = e["line"]
        kind = ("model" if "model at pattern" in ln else "exhausted" if "no input pattern" in ln
                else "declined" if "for the work limit" in ln else None)
        if kind:
            files = glob.glob(str(BENCH / f"{h}-*.cnf.xz"))
            out[h] = (kind, os.path.basename(files[0])[33:-7] if files else "?", ln)
    return out


def families():
    fam = {}
    for line in (STAR / "results.jsonl").open():
        r = json.loads(line)
        fam[r["hash"]] = r.get("family") or "?"
    return fam


def simab(which, h, env=None, cert=None):
    cmd = [str(SIMAB), which, str(WORK / "cnf" / f"{h}.cnf"), "1"] + ([str(cert)] if cert else [])
    return subprocess.run(cmd, capture_output=True, text=True, env={**os.environ, **(env or {})}).stdout.strip()


def parse(line):
    """A line of simab as a dictionary."""
    if not line:
        return None
    d = {"answer": line.split()[1], "line": line}
    for key, pat in (("inputs", r"inputs (\d+)"), ("tested", r"tested (\S+) of"), ("patterns", r"tested \S+ of (\S+)"),
                     ("work", r"work (\S+) of"), ("full_work", r"work \S+ of (\S+)"), ("row", r"row (\d+)"), ("cpu", r"cpu (\S+)"),
                     ("cycles", r"cycles (\S+)"), ("instructions", r"instructions (\S+)")):
        m = re.search(pat, line)
        if m:
            d[key] = float(m.group(1))
    return d


def unpack():
    (WORK / "cnf").mkdir(parents=True, exist_ok=True)
    for h in instances():
        out = WORK / "cnf" / f"{h}.cnf"
        if not out.exists() or out.stat().st_size == 0:
            out.write_bytes(lzma.open(glob.glob(str(BENCH / f"{h}-*.cnf.xz"))[0]).read())
    print(len(list((WORK / "cnf").glob("*.cnf"))), "formulas in", WORK / "cnf")


def run(which, jobs, only):
    (WORK / "out").mkdir(parents=True, exist_ok=True)
    inst = {h: v for h, v in instances().items() if not only or any(h.startswith(o) for o in only)}

    def one(h):
        line = simab(which, h, cert=WORK / "out" / f"{h}.{which}.esim")
        (WORK / "out" / f"{h}.{which}.log").write_text(line + "\n")
        print(inst[h][1][:40], line, flush=True)

    # the run's own times, least first, so that the quick ones are in early
    order = sorted((h for h in inst if inst[h][0] != "declined"), key=lambda h: float(re.search(r"\(([0-9.]+)s", inst[h][2]).group(1)))
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(one, order))


def plan():
    out = {h: parse(simab("new", h, env={"SIMAB_SECS": "0", "SIMAB_WORK": "1e18"})) for h in instances()}
    assert all(p["answer"] == "timeout" and "work" in p for p in out.values())
    (WORK / "plan.json").write_text(json.dumps(out, indent=1) + "\n")
    print(len(out), "plans in", WORK / "plan.json")


def report():
    inst, fam = instances(), families()
    plans = json.loads((WORK / "plan.json").read_text())
    rows, bad = {}, []
    for h, (kind, name, old_line) in sorted(inst.items(), key=lambda kv: (kv[1][0], fam.get(kv[0], ""), kv[1][1])):
        p = plans[h]
        r = {"name": name, "family": fam.get(h, "?"), "run": kind, "inputs": int(p["inputs"]), "patterns": 2.0 ** int(p["inputs"]),
             "work": p["work"], "full_work": p["full_work"]}
        log = WORK / "out" / f"{h}.new.log"
        new = parse(log.read_text().strip()) if log.exists() else None
        if kind == "declined":
            pass
        elif new is None:
            bad.append(f"{name}: no result")
        elif kind == "model":
            m = re.search(r"model at pattern (\S+) of (\S+)", old_line)
            r["run_tested"] = float(m.group(1))
            r["tested"] = new["tested"]
            if new["answer"] != "SAT":
                bad.append(f"{name}: the run found a model, the new sweep says {new['answer']}")
        else:
            if (new["work"], new["full_work"]) != (p["work"], p["full_work"]):
                bad.append(f"{name}: the sweep's word operations are not the plan's")
            cert = WORK / "out" / f"{h}.new.esim"
            theirs = CERTS / f"{h}.hydra_star_satsuma.proof"
            if new["answer"] != "UNSAT":
                bad.append(f"{name}: the run exhausted the patterns, the new sweep says {new['answer']}")
            elif theirs.exists() and theirs.open("rb").read(4) == b"esim":
                r["certificate"] = "the run's"
                if theirs.read_bytes() != cert.read_bytes():
                    bad.append(f"{name}: the certificate differs from the run's")
            else:  # another stage answered in the run: the old sweep's certificate, where it was made
                old = WORK / "out" / f"{h}.old.esim"
                r["certificate"] = "the old sweep's" if old.exists() else "not compared"
                if old.exists() and old.read_bytes() != cert.read_bytes():
                    bad.append(f"{name}: the certificate differs from the old sweep's")
        rows[h] = r
    print("== every sweep: run, family, instance, inputs, word operations of all, share")
    for h, r in rows.items():
        share = f"{r['work']:.3e} of {r['full_work']:.3e}  {100 * r['work'] / r['full_work']:5.1f}%"
        stop = f"  model after {100 * r['tested'] / r['patterns']:5.1f}% of the patterns, in the run {100 * r['run_tested'] / r['patterns']:5.1f}%" if "tested" in r else ""
        print(f"  {r['run']:9} {r['family'][:28]:28} {r['name'][:38]:38} {r['inputs']:2d}  {share}{stop}")
    print("\n== exhausted sweeps by family: instances, inputs, share of the word operations, least to most; all of them together")
    ex = [r for r in rows.values() if r["run"] == "exhausted"]
    for f in sorted({r["family"] for r in ex}):
        g = [r for r in ex if r["family"] == f]
        s = sorted(r["work"] / r["full_work"] for r in g)
        ins = sorted({r["inputs"] for r in g})
        print(f"  {f[:36]:36} {len(g):2d}  {ins[0]} to {ins[-1]}  {100 * s[0]:5.1f}% to {100 * s[-1]:5.1f}%   "
              f"{sum(r['work'] for r in g):.3e} of {sum(r['full_work'] for r in g):.3e}  {100 * sum(r['work'] for r in g) / sum(r['full_work'] for r in g):5.1f}%")
    tw, tf = sum(r["work"] for r in ex), sum(r["full_work"] for r in ex)
    same = {k: sum(1 for r in ex if r.get("certificate") == k) for k in ("the run's", "the old sweep's")}
    print(f"  all {len(ex)}: {tw:.3e} of {tf:.3e} word operations, {100 * tw / tf:.1f}%; "
          f"certificates compared with the run's: {same['the run' + chr(39) + 's']}, with the old sweep's: {same['the old sweep' + chr(39) + 's']}")
    mo = [r for r in rows.values() if "tested" in r]
    if mo:
        new = sorted(r["tested"] / r["patterns"] for r in mo)
        old = sorted(r["run_tested"] / r["patterns"] for r in mo)
        # what a sweep to the model costs: the share of the patterns, times the share of the word operations a block
        cost = lambda r, key: r[key] / r["patterns"] * r["full_work"] * (r["work"] / r["full_work"] if key == "tested" else 1)
        print(f"\n== {len(mo)} sweeps that end at a model: they stop after {100 * new[0]:.1f}% to {100 * new[-1]:.1f}% of the patterns "
              f"(mean {100 * sum(new) / len(new):.1f}%); in the run {100 * old[0]:.1f}% to {100 * old[-1]:.1f}% (mean {100 * sum(old) / len(old):.1f}%)")
        sh = sorted(r["work"] / r["full_work"] for r in mo)
        print(f"  a block costs {100 * sh[0]:.1f}% to {100 * sh[-1]:.1f}% of its word operations; word operations to the model: "
              f"{sum(cost(r, 'tested') for r in mo):.3e}; in the run {sum(cost(r, 'run_tested') for r in mo):.3e}")
    de = [r for r in rows.values() if r["run"] == "declined"]
    if de:
        print("\n== over the work limit in the run: instance, inputs, word operations")
        for r in de:
            print(f"  {r['name'][:38]:38} {r['inputs']:2d}  {r['work']:.3e} of {r['full_work']:.3e}  {100 * r['work'] / r['full_work']:5.1f}%")
    print("\n== disagreements with the run:", bad or "none")
    out = STAR / "sim_block_order.json"
    out.write_text(json.dumps({"source": "tools/prototypes/simab/sweeps.py report", "instances": rows}, indent=0) + "\n")
    print("wrote", out)
    sys.exit(1 if bad else 0)


def ab(out, specs):
    inst = instances()
    res = {}
    for spec in specs:
        parts = spec.split(":")
        h = next(k for k in inst if k.startswith(parts[0]))
        secs = parts[2] if len(parts) > 2 else None
        r = res.setdefault(h, {"name": inst[h][1], "cut": secs, "new": [], "old": []})
        for _ in range(int(parts[1])):
            for which in ("new", "old"):
                line = simab(which, h, env={"SIMAB_SECS": secs} if secs else None)
                r[which].append(parse(line))
                print(spec, line, flush=True)
                Path(out).write_text(json.dumps(res, indent=1) + "\n")
    print("== the best round of each")
    for r in res.values():
        work = next((x for x in r["new"] if "work" in x), None)
        share = f"{100 * work['work'] / work['full_work']:5.1f}%" if work else "     ?"
        if r["cut"]:
            rate = {k: max(x["tested"] / x["cycles"] for x in r[k]) for k in ("new", "old")}
            print(f"  {r['name'][:34]:34} word operations {share}  patterns per cycle: new {rate['new']:.4f}, old {rate['old']:.4f}, "
                  f"new/old {rate['new'] / rate['old']:.2f}")
        else:
            best = {k: min(r[k], key=lambda x: x["cycles"]) for k in ("new", "old")}
            print(f"  {r['name'][:34]:34} word operations {share}  cycles: new {best['new']['cycles']:.3e}, old {best['old']['cycles']:.3e}, "
                  f"old/new {best['old']['cycles'] / best['new']['cycles']:.2f}; CPU seconds of those rounds: "
                  f"new {best['new']['cpu']:.2f}, old {best['old']['cpu']:.2f}")


def rows(out, rounds, jobs, sizes, specs):
    inst = instances()
    res = json.loads(Path(out).read_text()) if Path(out).exists() else {}
    cases = []
    for spec in specs:
        parts = spec.split(":")
        h = next(k for k in inst if k.startswith(parts[0]))
        secs = parts[1] if len(parts) > 1 else None
        for size in sizes:
            key = f"{h}:{secs or ''}:{size}"
            r = res.setdefault(key, {"name": inst[h][1], "cut": secs, "row_log2": int(size), "plan": None, "rounds": []})
            # rows of exactly this length: no halving for the size of the block, and no work limit
            fixed = {"SIMAB_ROW": size, "SIMAB_BLOCK": str(1 << 40), "SIMAB_WORK": "1e18"}
            if r["plan"] is None:  # everything but the sweep, and the sweep's word operations
                env = {**fixed, "SIMAB_SECS": "0"}
                r["plan"] = min((parse(simab("new", h, env=env)) for _ in range(3)), key=lambda x: x["cycles"])
            cases.append((h, secs, fixed, r))
    for rnd in range(rounds):
        for h, secs, fixed, r in cases:
            env = {**fixed, **({"SIMAB_SECS": secs} if secs else {})}
            with ThreadPoolExecutor(jobs) as pool:
                lines = list(pool.map(lambda _: simab("new", h, env=env), range(jobs)))
            r["rounds"].append([parse(x) for x in lines])
            print(rnd, r["name"][:30], lines[0], flush=True)
            Path(out).write_text(json.dumps(res, indent=1) + "\n")
    print(f"== {jobs} at a time: instance, words a row, share of the patterns swept, the sweep's cycles, word operations per cycle, "
          "and that against the best row length")
    by = {}
    for r in res.values():
        best = None
        for group in r["rounds"]:
            cyc = sum(x["cycles"] for x in group) / len(group) - r["plan"]["cycles"]
            share = sum(x["tested"] / x["patterns"] if "tested" in x else 1.0 for x in group) / len(group)
            rate = r["plan"]["work"] * share / cyc
            if best is None or rate > best[0]:
                best = (rate, cyc, share)
        if best:
            by.setdefault((r["name"], r["cut"]), []).append((int(r["plan"]["row"]), best))
    for (name, cut), lst in by.items():
        top = max(b[0] for _, b in lst)
        for row, b in lst:
            print(f"  {name[:34]:34} {row:5d} {100 * b[2]:5.1f}%  {b[1]:.3e}  {b[0]:.3f}  {b[0] / top:.2f}")


def bins(out, rounds, jobs, other, specs):
    inst = instances()
    exe = {"this": str(SIMAB), "other": str(Path(other).resolve())}

    def one(which, h, env):
        cmd = [exe[which], "new", str(WORK / "cnf" / f"{h}.cnf"), "1"]
        return parse(subprocess.run(cmd, capture_output=True, text=True, env={**os.environ, **env}).stdout.strip())

    res = {}
    for spec in specs:
        parts = spec.split(":")
        h = next(k for k in inst if k.startswith(parts[0]))
        secs = parts[1] if len(parts) > 1 else None
        plan = {w: min((one(w, h, {"SIMAB_SECS": "0", "SIMAB_WORK": "1e18"}) for _ in range(3)), key=lambda x: x["cycles"]) for w in exe}
        assert plan["this"]["work"] == plan["other"]["work"], "the two builds plan different sweeps"
        res[h] = {"name": inst[h][1], "cut": secs, "plan": plan, "this": [], "other": []}
    for rnd in range(rounds):
        for h, r in res.items():
            for w in exe:
                env = {"SIMAB_WORK": "1e18", **({"SIMAB_SECS": r["cut"]} if r["cut"] else {})}
                with ThreadPoolExecutor(jobs) as pool:
                    group = list(pool.map(lambda _: one(w, h, env), range(jobs)))
                assert len({x["answer"] for x in group}) == 1
                r[w].append(group)
                print(rnd, r["name"][:30], w, group[0]["line"], flush=True)
                Path(out).write_text(json.dumps(res, indent=1) + "\n")
    print(f"== {jobs} at a time: instance, word operations per cycle of this build and of the other, the other over this")
    for r in res.values():
        rate = {}
        for w in exe:
            best = 0.0
            for group in r[w]:
                cyc = sum(x["cycles"] for x in group) / len(group) - r["plan"][w]["cycles"]
                share = sum(x["tested"] / x["patterns"] if "tested" in x else 1.0 for x in group) / len(group)
                best = max(best, r["plan"][w]["work"] * share / cyc)
            rate[w] = best
        answers = {w: {x["answer"] for g in r[w] for x in g} for w in exe}
        same = "" if r["cut"] or answers["this"] == answers["other"] else "  ANSWERS DIFFER"
        print(f"  {r['name'][:34]:34} {rate['this']:.3f}  {rate['other']:.3f}  {rate['other'] / rate['this']:.2f}{same}")


if args[0] == "unpack":
    unpack()
elif args[0] == "run":
    run(args[1], int(args[2]) if len(args) > 2 else 3, args[3:])
elif args[0] == "plan":
    plan()
elif args[0] == "report":
    report()
elif args[0] == "ab":
    ab(args[1], args[2:])
elif args[0] == "bins":
    bins(args[1], int(args[2]), int(args[3]), args[4], args[5:])
elif args[0] == "rows":
    rows(args[1], int(args[2]), int(args[3]), args[4].split(","), args[5:])
else:
    sys.exit(__doc__)

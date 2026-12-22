#!/usr/bin/env python3
"""report.py: the results of a pilot.py run as a Markdown report.

  report.py --list instances.jsonl --pass1 RUN/pass1 [--pass2 RUN/pass2] [--title TEXT] > report.md

--pass1 is the run with default options; --pass2, if given, is the run of its UNSAT
instances with --pbp, with the verdicts of checkproofs.py in checks.jsonl.
The report states counts, every decided instance with its time and how its answer was
checked, the undecided ones by family, and how much of the run was measured under load.
"""
import argparse
import collections
import json
import sys
from pathlib import Path


def last_records(path):
    recs = {}
    p = Path(path)
    if p.exists():
        for line in open(p):
            if line.strip():
                r = json.loads(line)
                recs[r["hash"]] = r
    return recs


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--list", required=True)
    ap.add_argument("--pass1", required=True)
    ap.add_argument("--pass2")
    ap.add_argument("--title", default="Tactix on the instances hydra_star_satsuma leaves open")
    a = ap.parse_args()
    insts = [json.loads(l) for l in open(a.list) if l.strip()]
    r1 = last_records(Path(a.pass1) / "results.jsonl")
    r2 = last_records(Path(a.pass2) / "results.jsonl") if a.pass2 else {}
    ck = last_records(Path(a.pass2) / "checks.jsonl") if a.pass2 else {}
    out = []
    w = out.append
    w(f"# {a.title}\n")
    run = [i for i in insts if i["hash"] in r1]
    count = collections.Counter(r1[i["hash"]]["result"] for i in run)
    decided = [i for i in run if r1[i["hash"]]["result"] in ("SAT", "UNSAT")]
    mism = [i for i in run if r1[i["hash"]].get("mismatch")]
    wrong = [i for i in run if r1[i["hash"]]["result"] == "WRONG_MODEL"]
    cont = [i for i in run if r1[i["hash"]].get("contended")]
    w(f"- Instances in the list: {len(insts)}. With a result: {len(run)}.")
    w("- Results: " + ", ".join(f"{k} {v}" for k, v in sorted(count.items())) + ".")
    w(f"- Decided: {len(decided)} of {len(run)}.")
    w(f"- Answers that contradict the index: {len(mism)}. Models that fail a clause: {len(wrong)}.")
    w(f"- Results measured under load (`contended`): {len(cont)}.")
    if run:
        lim = r1[run[0]["hash"]].get("cpu_limit")
        w(f"- Limit: {lim:.0f} CPU seconds a run. Proof file: {'on' if r1[run[0]['hash']].get('with_proof') else 'off'}.")
    w("")
    if mism or wrong:
        w("## Wrong or contradicted answers\n")
        for i in mism + wrong:
            r = r1[i["hash"]]
            w(f"- {i['name']}: Tactix {r['result']}, index {i.get('status')}, {r.get('model') or ''}")
        w("")
    w("## Decided instances\n")
    w("| family | instance | answer | CPU s | known | check | under load |")
    w("|---|---|---|---|---|---|---|")
    for i in sorted(decided, key=lambda i: r1[i["hash"]]["cpu_s"]):
        r = r1[i["hash"]]
        if r["result"] == "SAT":
            check = "model satisfies every clause" if (r.get("model") or "").startswith("MODEL OK") else f"model not checked: {r.get('model')}"
        else:
            c = ck.get(i["hash"])
            p = r2.get(i["hash"])
            if c and p:
                check = f"{c['verdict']} by VeriPB in {c.get('check_cpu_s')} s; the run with --pbp took {p['cpu_s']} s and gave {p['result']}"
            elif p:
                check = f"run with --pbp: {p['result']} in {p['cpu_s']} s; proof not checked"
            else:
                check = f"not checked (route {r.get('proof_route')}, {r.get('proof_bytes')} bytes)"
        w(f"| {i['family']} | {i['name']} | {r['result']} | {r['cpu_s']:.1f} | {i.get('status') or ''} | {check} | {'yes' if r.get('contended') else 'no'} |")
    w("")
    und = [i for i in run if r1[i["hash"]]["result"] not in ("SAT", "UNSAT")]
    w("## Not decided\n")
    fam = collections.defaultdict(list)
    for i in und:
        fam[i["family"]].append(r1[i["hash"]]["result"])
    w("| family | instances | results |")
    w("|---|---|---|")
    for f in sorted(fam):
        c = collections.Counter(fam[f])
        w(f"| {f} | {len(fam[f])} | " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())) + " |")
    w("")
    # the load
    lp = Path(a.pass1) / "load.log"
    if lp.exists():
        vals = []
        for line in open(lp):
            f = line.split()
            if len(f) >= 7 and f[5] == "running" and int(f[6]) > 0:
                vals.append(float(f[2]))
        if vals:
            vals.sort()
            over = sum(1 for v in vals if v > 300)
            w("## Load of the other processes while solvers ran\n")
            w(f"- Samples: {len(vals)}, one every 30 s. Median {vals[len(vals)//2]:.0f}% of one core, "
              f"largest {vals[-1]:.0f}%. Over 300%: {over} samples, {100.0*over/len(vals):.1f}%.")
            w("")
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())

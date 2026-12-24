#!/usr/bin/env python3
"""The 27 instances of the three families that the recognisers of 23 December were built for, with
every tactic on, as the solver runs by default: `ecgrid6x*`, `hgen8-*` and `randomG-n*-d05` of
the anniversary 2022 list.

usage: targets.py SAT WORK_DIR OUT.jsonl [AB.jsonl]

One record an instance: the answer, the prover, the time the solver logs, the proof's size, and
veripb's verdict on the proof with its seconds. No engine runs (--stop-at-fallthrough).

With AB.jsonl, ab.py's records, the instances are instead the other ones that the new build
answers and the old build does not, on either list: ab.py runs two tactics only, and this shows
what the solver does with them when every tactic is on.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import time

BENCH = os.environ.get("BENCH_DIR", "/Users/greg/projects/sat_benchmarks")


def main():
    sat, work, out_path = sys.argv[1:4]
    veripb = shutil.which("veripb") or os.path.expanduser("~/.cargo/bin/veripb")
    by_hash = {name.split("-", 1)[0]: os.path.join(BENCH, name) for name in os.listdir(BENCH) if name.endswith(".cnf.xz")}
    built_for = r"(ecgrid6x|hgen8-|randomG-n\d+-d05)"
    if len(sys.argv) > 4:
        changed = [d for d in map(json.loads, open(sys.argv[4])) if "new" in d and d["old"]["answer"] != d["new"]["answer"]]
        pick = [{"hash": d["hash"], "filename": d["name"], "status": d["status"]} for d in changed if not re.match(built_for, d["name"])]
    else:
        rows = [json.loads(line) for line in open(os.path.join(BENCH, "anni_2022.jsonl"))]
        pick = [r for r in rows if re.match(built_for, r["filename"])]
    pick.sort(key=lambda r: r["filename"])
    os.makedirs(work, exist_ok=True)
    cnf, proof = os.path.join(work, "cur.cnf"), os.path.join(work, "p.pbp")
    with open(out_path, "w") as out:
        for r in pick:
            with open(cnf, "wb") as f:
                subprocess.run(["xz", "-dc", by_hash[r["hash"]]], stdout=f, check=True)
            if os.path.exists(proof):
                os.remove(proof)
            with open(cnf, "rb") as f:
                p = subprocess.run([sat, "-b", "hydra_star_satsuma", "--stop-at-fallthrough", "-t", "300", "--proof", proof],
                                   stdin=f, capture_output=True)
            err = p.stderr.decode(errors="replace")
            s = [line for line in p.stdout.decode(errors="replace").splitlines() if line.startswith("s ")]
            rec = {"hash": r["hash"], "name": r["filename"], "status": r.get("status"), "answer": s[-1][2:] if s else "none"}
            for key, pattern in [("prover", r"prover=(\S+)"), ("proof_format", r"proof-format=(\S+)"), ("answer_ms", r"c UNSAT in ([0-9.]+)ms"),
                                 ("cook_shape", r"Cook shape (.*?) in"), ("xors_in_refutation", r"\((\d+) XORs in refutation")]:
                m = re.search(pattern, err)
                if m:
                    rec[key] = m.group(1)
            rec["proof_bytes"] = os.path.getsize(proof) if os.path.exists(proof) else 0
            if rec["proof_bytes"]:
                t0 = time.time()
                v = subprocess.run([veripb, "--cnf", cnf, proof], capture_output=True)
                said = (v.stdout + v.stderr).decode(errors="replace")
                rec["veripb"] = "VERIFIED UNSATISFIABLE" if v.returncode == 0 and "s VERIFIED UNSATISFIABLE" in said else "NOT VERIFIED"
                rec["veripb_s"] = round(time.time() - t0, 2)
            out.write(json.dumps(rec) + "\n")
            out.flush()
    for path in (cnf, proof):
        if os.path.exists(path):
            os.remove(path)


if __name__ == "__main__":
    main()

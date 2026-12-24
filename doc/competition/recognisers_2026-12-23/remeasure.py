#!/usr/bin/env python3
"""Repeat the instances of ab.py's records on which one build used more CPU than the other.

usage: remeasure.py OLD_SAT NEW_SAT AB.jsonl WORK_DIR OUT.jsonl [REPEATS] [HASH ...]

ab.py runs each build once. At utility priority a process moves between cores of two speeds, so
one pair of CPU times does not say which build is slower. Here each instance runs REPEATS times
(default 5) with each build, the builds in turn, and the least CPU time of a build is its cost.

Without HASH arguments the instances are those with the same answer from both builds where one
build's CPU time is higher by more than 0.2 s and 20%, the test of report.py.

Start it under `taskpolicy -c utility`, as ab.py.
"""
import json
import os
import subprocess
import sys

import ab


def main():
    old, new, ab_path, work, out_path = sys.argv[1:6]
    repeats = int(sys.argv[6]) if len(sys.argv) > 6 else 5
    recs = {d["hash"]: d for d in map(json.loads, open(ab_path)) if "new" in d}
    hashes = sys.argv[7:]
    if not hashes:
        for d in recs.values():
            o, n = d["old"]["cpu_s"], d["new"]["cpu_s"]
            if d["old"]["answer"] == d["new"]["answer"] and abs(n - o) > 0.2 and max(o, n) > 1.2 * min(o, n):
                hashes.append(d["hash"])
    paths = {r["hash"]: r["xz_path"] for r in ab.instances()}
    os.makedirs(work, exist_ok=True)
    cnf, proof = os.path.join(work, "re.cnf"), os.path.join(work, "re.pbp")
    done = {json.loads(line)["hash"] for line in open(out_path)} if os.path.exists(out_path) else set()
    with open(out_path, "a") as out:
        for h in hashes:
            if h in done:
                continue
            d = recs[h]
            with open(cnf, "wb") as f:
                subprocess.run(["xz", "-dc", paths[h]], stdout=f, check=True)
            cpu = {"old": [], "new": []}
            answers = set()
            for i in range(repeats):
                arms = [("old", old), ("new", new)]
                if i % 2 == 1:
                    arms.reverse()
                for arm, binary in arms:
                    r = ab.run(binary, cnf, proof)
                    cpu[arm].append(r["cpu_s"])
                    answers.add((arm, r["answer"]))
            rec = {"hash": h, "name": d["name"], "once": {"old": d["old"]["cpu_s"], "new": d["new"]["cpu_s"]},
                   "cpu_s": cpu, "least": {arm: min(ts) for arm, ts in cpu.items()}, "answers": sorted(answers)}
            out.write(json.dumps(rec) + "\n")
            out.flush()
            print(f"{d['name'][:44].ljust(44)} once: old {rec['once']['old']:6.2f} new {rec['once']['new']:6.2f} | "
                  f"least of {repeats}: old {rec['least']['old']:6.2f} new {rec['least']['new']:6.2f} "
                  f"({rec['least']['new'] / rec['least']['old']:.3f} of old)", flush=True)
    for path in (cnf, proof):
        if os.path.exists(path):
            os.remove(path)
    print("end", flush=True)


if __name__ == "__main__":
    main()

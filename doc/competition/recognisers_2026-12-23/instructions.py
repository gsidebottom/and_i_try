#!/usr/bin/env python3
"""Instructions that each build executes on named instances: a cost that does not depend on the core.

usage: instructions.py OLD_SAT NEW_SAT WORK_DIR OUT.jsonl RUNS NAME_PREFIX [NAME_PREFIX ...]

At utility priority a process moves between cores of two speeds, so its CPU time is not a measure
of its work. `/usr/bin/time -l` of macOS reports the instructions retired, which is one. Each
build runs RUNS times on each instance whose file name starts with a NAME_PREFIX, the builds in
turn, with the arguments of ab.py. One record an instance. Start it under `taskpolicy -c utility`.
"""
import json
import os
import re
import subprocess
import sys

import ab


def run(binary, cnf, proof):
    with open(cnf, "rb") as f:
        p = subprocess.run(["/usr/bin/time", "-l", binary] + ab.ARGS + ["--proof", proof], stdin=f, capture_output=True, timeout=900)
    out, err = p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")
    s = [line for line in out.splitlines() if line.startswith("s ")]
    rec = {"answer": s[-1][2:] if s else "none"}
    for key, pattern in [("instructions", r"(\d+)\s+instructions retired"), ("cycles", r"(\d+)\s+cycles elapsed")]:
        m = re.search(pattern, err)
        rec[key] = int(m.group(1)) if m else None
    m = re.search(r"([0-9.]+) user", err)
    rec["user_s"] = float(m.group(1)) if m else None
    return rec


def main():
    old, new, work, out_path = sys.argv[1:5]
    runs = int(sys.argv[5])
    prefixes = sys.argv[6:]
    os.makedirs(work, exist_ok=True)
    cnf, proof = os.path.join(work, "in.cnf"), os.path.join(work, "in.pbp")
    done = {json.loads(line)["hash"] for line in open(out_path)} if os.path.exists(out_path) else set()
    with open(out_path, "a") as out:
        for row in ab.instances():
            if row["hash"] in done or not any(row["name"].startswith(p) for p in prefixes):
                continue
            with open(cnf, "wb") as f:
                subprocess.run(["xz", "-dc", row["xz_path"]], stdout=f, check=True)
            rec = {"hash": row["hash"], "name": row["name"], "old": [], "new": []}
            for i in range(runs):
                arms = [("old", old), ("new", new)]
                if i % 2 == 1:
                    arms.reverse()
                for arm, binary in arms:
                    rec[arm].append(run(binary, cnf, proof))
            out.write(json.dumps(rec) + "\n")
            out.flush()
            o = [r["instructions"] / 1e9 for r in rec["old"]]
            n = [r["instructions"] / 1e9 for r in rec["new"]]
            print(f"{row['name'][:44].ljust(44)} billions of instructions: old {min(o):8.3f} to {max(o):8.3f}, "
                  f"new {min(n):8.3f} to {max(n):8.3f}; least new / least old {min(n) / min(o):.3f}", flush=True)
    for path in (cnf, proof):
        if os.path.exists(path):
            os.remove(path)
    print("end", flush=True)


if __name__ == "__main__":
    main()

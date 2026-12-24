#!/usr/bin/env python3
"""The Cook prover and the XOR stage of two builds of `sat`, on the instances of the scored 2026
list and of the anniversary 2022 list.

usage: ab.py OLD_SAT NEW_SAT OUT.jsonl WORK_DIR [SIZES.jsonl] [HOURS]

Each instance is unpacked once into WORK_DIR and run by both builds, one after the other, as

    sat -b hydra_star_satsuma --cook --xor --stop-at-fallthrough -t 300 --proof WORK_DIR/p.pbp

so only the two tactics that the recognisers of 23 December changed run, a refutation needs its
proof, and no engine runs. The build that runs first alternates from instance to instance.

- An instance on both lists runs once; the smallest file goes first.
- A hash that OUT.jsonl already holds is skipped: the same command resumes a stopped run.
- SIZES.jsonl has one record with "hash" and "m" (clauses) for each instance. An instance of more
  than 5.1 million clauses is recorded as skipped: both tactics are off above 5 million.
- After HOURS no new instance starts.
- A proof of an UNSAT answer of NEW_SAT that OLD_SAT does not give is kept in WORK_DIR/proofs with
  its formula, for the check by veripb (check.py).

Start it under `taskpolicy -c utility`: its children inherit the priority.
"""
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import time

BENCH = os.environ.get("BENCH_DIR", "/Users/greg/projects/sat_benchmarks")
LISTS = [("scored", "main_track_2026_scored.jsonl"), ("anni", "anni_2022.jsonl")]
ARGS = ["-b", "hydra_star_satsuma", "--cook", "--xor", "--stop-at-fallthrough", "-t", "300"]
MAX_CLAUSES = 5_100_000


def instances():
    """One row for each distinct hash, the smallest file first."""
    rows, seen = [], {}
    # a list's xz_path can differ from the file's name (a # in the name): find the file by its hash
    by_hash = {name.split("-", 1)[0]: os.path.join(BENCH, name) for name in os.listdir(BENCH) if name.endswith(".cnf.xz")}
    for tag, name in LISTS:
        for line in open(os.path.join(BENCH, name)):
            d = json.loads(line)
            if d["hash"] in seen:
                seen[d["hash"]]["lists"].append(tag)
                continue
            path = d["xz_path"] if os.path.exists(d["xz_path"]) else by_hash[d["hash"]]
            row = {"hash": d["hash"], "name": d["filename"], "lists": [tag], "family": d.get("family"),
                   "status": d.get("status"), "xz_path": path, "xz_bytes": os.path.getsize(path)}
            seen[d["hash"]] = row
            rows.append(row)
    return sorted(rows, key=lambda r: (r["xz_bytes"], r["hash"]))


def cpu_children():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def run(binary, cnf, proof):
    """One build on one formula: what it answered, what the two tactics logged, and its cost."""
    if os.path.exists(proof):
        os.remove(proof)
    t0, c0 = time.time(), cpu_children()
    try:
        with open(cnf, "rb") as f:
            p = subprocess.run([binary] + ARGS + ["--proof", proof], stdin=f, capture_output=True, timeout=900)
        out, err, code = p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace"), p.returncode
    except subprocess.TimeoutExpired:
        out, err, code = "", "harness timeout", -9
    rec = {"wall_s": round(time.time() - t0, 3), "cpu_s": round(cpu_children() - c0, 3), "exit": code}
    s = [line for line in out.splitlines() if line.startswith("s ")]
    rec["answer"] = s[-1][2:] if s else "none"
    for key, pattern in [
        ("prover", r"prover=(\S+)"),
        ("proof_format", r"proof-format=(\S+)"),
        ("cook_shape", r"Cook shape (.*?) in [0-9.]+ms"),
        ("xors", r"xor stage: (\d+) XOR\(s\)"),
        ("xor_ms", r"xor stage: .*\(([0-9.]+)ms\)"),
        ("xor_unsat_ms", r"XOR system inconsistent \(GF\(2\) GE, ([0-9.]+)ms\)"),
        ("xors_in_refutation", r"\((\d+) XORs in refutation"),
        ("handoff_ms", r"engine hand-off at ([0-9.]+)ms"),
        ("answer_ms", r"c (?:UNSAT|SAT) in ([0-9.]+)ms"),
    ]:
        m = re.search(pattern, err)
        if m:
            rec[key] = m.group(1)
    if "no proof could be written" in err:
        rec["no_proof"] = True
    rec["proof_bytes"] = os.path.getsize(proof) if os.path.exists(proof) else 0
    return rec


def main():
    old, new, out_path, work = sys.argv[1:5]
    sizes = {}
    if len(sys.argv) > 5 and sys.argv[5]:
        sizes = {d["hash"]: d["m"] for d in map(json.loads, open(sys.argv[5])) if "m" in d}
    stop_at = time.time() + float(sys.argv[6]) * 3600 if len(sys.argv) > 6 else None
    os.makedirs(os.path.join(work, "proofs"), exist_ok=True)
    done = {json.loads(line)["hash"] for line in open(out_path)} if os.path.exists(out_path) else set()
    todo = [r for r in instances() if r["hash"] not in done]
    print(f"{len(todo)} instances to run, {len(done)} already in {out_path}", flush=True)
    cnf, proof = os.path.join(work, "cur.cnf"), os.path.join(work, "p.pbp")
    not_started = 0
    with open(out_path, "a") as out:
        for i, row in enumerate(todo):
            if stop_at and time.time() > stop_at:
                not_started = len(todo) - i
                break
            rec = {k: v for k, v in row.items() if k != "xz_path"}
            m = sizes.get(row["hash"])
            if m is not None and m > MAX_CLAUSES:
                rec["skipped"] = f"{m} clauses: both tactics are off"
            else:
                with open(cnf, "wb") as f:
                    unpacked = subprocess.run(["xz", "-dc", row["xz_path"]], stdout=f).returncode
                if unpacked != 0:
                    rec["skipped"] = f"xz failed with {unpacked}"
                else:
                    arms = [("old", old), ("new", new)]
                    if i % 2 == 1:
                        arms.reverse()
                    rec["first"] = arms[0][0]
                    for arm, binary in arms:
                        rec[arm] = run(binary, cnf, proof)
                        if arm == "new" and rec[arm]["answer"] == "UNSATISFIABLE" and rec[arm]["proof_bytes"] > 0:
                            shutil.move(proof, os.path.join(work, "proofs", row["hash"] + ".new.pbp"))
                    if rec["new"]["answer"] == "UNSATISFIABLE" and rec["old"]["answer"] != "UNSATISFIABLE":
                        shutil.copyfile(cnf, os.path.join(work, "proofs", row["hash"] + ".cnf"))
                    else:
                        kept = os.path.join(work, "proofs", row["hash"] + ".new.pbp")
                        if os.path.exists(kept):
                            os.remove(kept)
            out.write(json.dumps(rec) + "\n")
            out.flush()
            if (i + 1) % 200 == 0:
                print(f"{i + 1} of {len(todo)} at {time.strftime('%H:%M:%S')}", flush=True)
    for path in (cnf, proof):
        if os.path.exists(path):
            os.remove(path)
    print(f"end: {len(todo) - not_started} run, {not_started} not started", flush=True)


if __name__ == "__main__":
    main()

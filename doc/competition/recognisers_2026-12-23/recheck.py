#!/usr/bin/env python3
"""The answers that both builds of ab.py's records give: the proofs and the models.

usage: recheck.py OLD_SAT NEW_SAT AB.jsonl WORK_DIR OUT.jsonl [RUNS]

ab.py keeps, and check.py checks, only the proofs of the answers that the new build adds. The
change to parity_pbp.rs is in the path of every proof of the XOR stage, so a proof that both
builds write can differ between them. Here each build runs again, RUNS times (default 1), on
every instance that both answer, with the arguments of ab.py.

- Both refute it: veripb checks every proof of the new build. The record has, for each build and
  run, the proof's bytes and SHA-256 and what the tactic logged, and for each proof of the new
  build veripb's verdict and its seconds.
- Both find a model: each build's model is checked against every clause of the formula.

One record an instance. A hash that OUT.jsonl already holds is skipped. Start it under
`taskpolicy -c utility`, as ab.py.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

import ab
import noproof


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def main():
    old, new, ab_path, work, out_path = sys.argv[1:6]
    runs = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    veripb = shutil.which("veripb") or os.path.expanduser("~/.cargo/bin/veripb")
    recs = [d for d in map(json.loads, open(ab_path))
            if "new" in d and d["old"]["answer"] == d["new"]["answer"] != "UNKNOWN"]
    paths = {r["hash"]: r["xz_path"] for r in ab.instances()}
    os.makedirs(work, exist_ok=True)
    cnf, proof = os.path.join(work, "re.cnf"), os.path.join(work, "re.pbp")
    done = {json.loads(line)["hash"] for line in open(out_path)} if os.path.exists(out_path) else set()
    print(f"{len(recs)} instances that both builds answer, {len(done)} already in {out_path}", flush=True)
    with open(out_path, "a") as out:
        for d in recs:
            if d["hash"] in done:
                continue
            with open(cnf, "wb") as f:
                subprocess.run(["xz", "-dc", paths[d["hash"]]], stdout=f, check=True)
            rec = {"hash": d["hash"], "name": d["name"], "family": d["family"], "status": d["status"],
                   "answer": d["new"]["answer"], "old": [], "new": []}
            if rec["answer"] == "SATISFIABLE":
                for i in range(runs):
                    for arm, binary in [("old", old), ("new", new)]:
                        rec[arm].append(noproof.run(binary, cnf, ["--proof", proof]))
                out.write(json.dumps(rec) + "\n")
                out.flush()
                good = all(r["answer"] == "SATISFIABLE" and r.get("model_satisfies_every_clause") for r in rec["old"] + rec["new"])
                print(f"{d['name'][:56].ljust(56)} {rec['new'][0].get('prover', '?'):5} "
                      f"{'every model satisfies every clause' if good else 'A MODEL FAILS OR AN ANSWER DIFFERS'}", flush=True)
                continue
            for i in range(runs):
                for arm, binary in [("old", old), ("new", new)]:
                    r = ab.run(binary, cnf, proof)
                    r = {k: r[k] for k in ("answer", "prover", "proof_format", "cook_shape", "xors_in_refutation", "proof_bytes") if k in r}
                    if r["proof_bytes"] > 0:
                        r["sha256"] = sha256(proof)
                    if arm == "new":
                        if r["answer"] != "UNSATISFIABLE" or r["proof_bytes"] == 0:
                            r["veripb"] = "no proof to check"
                        else:
                            t0 = time.time()
                            try:
                                p = subprocess.run([veripb, "--cnf", cnf, proof], capture_output=True, timeout=3600)
                                said = (p.stdout + p.stderr).decode(errors="replace")
                                ok = p.returncode == 0 and "s VERIFIED UNSATISFIABLE" in said
                            except subprocess.TimeoutExpired:
                                said, ok = "veripb ran over 3600 s", False
                            r["veripb"] = "VERIFIED UNSATISFIABLE" if ok else "NOT VERIFIED"
                            r["seconds"] = round(time.time() - t0, 2)
                            if not ok:
                                r["said"] = said[-400:]
                    rec[arm].append(r)
            out.write(json.dumps(rec) + "\n")
            out.flush()
            verdicts = sorted({r["veripb"] for r in rec["new"]})
            same = len({r.get("sha256") for r in rec["old"] + rec["new"]}) == 1
            print(f"{d['name'][:56].ljust(56)} {rec['new'][0].get('prover', '?'):5} {', '.join(verdicts)}; "
                  f"{'the same proof file from every run' if same else 'proof files differ'}", flush=True)
    for path in (cnf, proof):
        if os.path.exists(path):
            os.remove(path)
    print("end", flush=True)


if __name__ == "__main__":
    main()

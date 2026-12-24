#!/usr/bin/env python3
"""veripb on every proof that ab.py kept: the UNSAT answers of the new build that the old build
does not give.

usage: check.py AB.jsonl WORK_DIR CHECKS.jsonl

One record a proof: the hash, veripb's verdict and its seconds. A hash that CHECKS.jsonl already
holds is skipped. veripb is taken from the PATH or from ~/.cargo/bin.
"""
import json
import os
import shutil
import subprocess
import sys
import time


def main():
    ab_path, work, out_path = sys.argv[1:4]
    veripb = shutil.which("veripb") or os.path.expanduser("~/.cargo/bin/veripb")
    done = {json.loads(line)["hash"] for line in open(out_path)} if os.path.exists(out_path) else set()
    with open(out_path, "a") as out:
        for d in map(json.loads, open(ab_path)):
            if "new" not in d or d["new"]["answer"] != "UNSATISFIABLE" or d["old"]["answer"] == "UNSATISFIABLE" or d["hash"] in done:
                continue
            cnf = os.path.join(work, "proofs", d["hash"] + ".cnf")
            proof = os.path.join(work, "proofs", d["hash"] + ".new.pbp")
            rec = {"hash": d["hash"], "name": d["name"], "proof_bytes": os.path.getsize(proof) if os.path.exists(proof) else 0}
            if rec["proof_bytes"] == 0:
                rec["veripb"] = "no proof file"
            else:
                t0 = time.time()
                p = subprocess.run([veripb, "--cnf", cnf, proof], capture_output=True)
                said = (p.stdout + p.stderr).decode(errors="replace")
                rec["veripb"] = "VERIFIED UNSATISFIABLE" if p.returncode == 0 and "s VERIFIED UNSATISFIABLE" in said else "NOT VERIFIED"
                rec["seconds"] = round(time.time() - t0, 2)
                if rec["veripb"] == "NOT VERIFIED":
                    rec["said"] = said[-400:]
            out.write(json.dumps(rec) + "\n")
            out.flush()
            print(rec["name"][:60].ljust(60), rec["veripb"], rec.get("seconds", ""), flush=True)


if __name__ == "__main__":
    main()

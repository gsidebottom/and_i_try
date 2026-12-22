#!/usr/bin/env python3
"""checkproofs.py: check the pseudo-Boolean proofs of a run of pilot.py with VeriPB.

  checkproofs.py --run-dir RUN --list instances.jsonl [--veripb PATH] [--limit SECONDS]

For every instance whose last record in RUN/results.jsonl is UNSAT and that has a proof in
RUN/proofs/, it writes the formula uncompressed, runs

    veripb --cnf --stats FORMULA.cnf PROOF

one proof at a time, and appends one line to RUN/checks.jsonl: the verdict (VERIFIED when
VeriPB exits 0 and prints "s VERIFIED UNSATISFIABLE", REJECTED when it ends otherwise,
TIMEOUT over the limit), VeriPB's CPU and wall time and its largest memory.  A proof that
already has a line is skipped.  VeriPB is not a verified checker; Tactix's own route puts
CakePB behind it, which this script does not run.

Cost: VeriPB's.  The script waits.
"""
import argparse
import json
import os
import resource
import subprocess
import sys
import time
from pathlib import Path


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--run-dir", required=True)
    ap.add_argument("--list", required=True)
    ap.add_argument("--veripb", default="veripb")
    ap.add_argument("--limit", type=float, default=40000.0, help="wall-clock seconds for one proof")
    a = ap.parse_args()
    d = Path(a.run_dir)
    inst = {}
    for line in open(a.list):
        if line.strip():
            r = json.loads(line)
            inst[r["hash"]] = r
    last = {}
    for line in open(d / "results.jsonl"):
        if line.strip():
            r = json.loads(line)
            last[r["hash"]] = r
    done = set()
    if (d / "checks.jsonl").exists():
        for line in open(d / "checks.jsonl"):
            if line.strip():
                done.add(json.loads(line)["hash"])
    version = subprocess.run([a.veripb, "--version"], capture_output=True, text=True).stdout.strip().splitlines()[-1:]
    todo = [r for r in last.values() if r["result"] == "UNSAT" and r["hash"] not in done]
    print(f"{len(todo)} proofs to check, {len(done)} checked already, with {version}")
    for r in todo:
        h = r["hash"]
        proof = d / "proofs" / f"{h}.proof"
        rec = dict(hash=h, name=r["name"], checker=" ".join(version), proof_bytes=None)
        if not proof.exists():
            rec.update(verdict="NO PROOF FILE")
        else:
            rec["proof_bytes"] = proof.stat().st_size
            with open(proof, "rb") as f:
                head = f.read(40)
            if not head.startswith(b"pseudo-Boolean proof"):
                rec.update(verdict="NOT A PBP PROOF")
            else:
                cnf = d / "proofs" / f"{h}.cnf"
                with open(cnf, "wb") as out:
                    x = subprocess.run(["xz", "-dc", inst[h]["xz_path"]], stdout=out)
                if x.returncode != 0:
                    rec.update(verdict="FORMULA UNREADABLE")
                else:
                    log = d / "proofs" / f"{h}.veripb"
                    t0 = time.time()
                    before = resource.getrusage(resource.RUSAGE_CHILDREN)
                    try:
                        with open(log, "w") as lf:
                            p = subprocess.run([a.veripb, "--cnf", "--stats", str(cnf), str(proof)],
                                               stdout=lf, stderr=subprocess.STDOUT, timeout=a.limit)
                        text = open(log, errors="replace").read()
                        ok = p.returncode == 0 and "s VERIFIED UNSATISFIABLE" in text
                        rec.update(verdict="VERIFIED" if ok else "REJECTED", exit_code=p.returncode,
                                   last_lines=text.strip().splitlines()[-3:])
                    except subprocess.TimeoutExpired:
                        rec.update(verdict="TIMEOUT")
                    after = resource.getrusage(resource.RUSAGE_CHILDREN)
                    rec.update(check_wall_s=round(time.time() - t0, 1),
                               check_cpu_s=round(after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime, 1),
                               max_rss_gb=round(after.ru_maxrss / 1e9, 2))
                cnf.unlink(missing_ok=True)
        with open(d / "checks.jsonl", "a") as f:
            f.write(json.dumps(rec) + "\n")
        print(f"  {rec['verdict']:10s} {r['name'][:50]:50s} proof {rec['proof_bytes']} bytes, "
              f"check {rec.get('check_cpu_s')} CPU s, solve {r['cpu_s']} CPU s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

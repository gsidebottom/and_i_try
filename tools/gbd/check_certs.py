#!/usr/bin/env python3
"""Check the certificates a duo run kept (duo.py start --keep-certs).

Every answer a job of RUN decided itself (rows not taken from another backend
or another run) is checked outside the solver, against the instance as the
benchmark set has it:

  UNSAT, proof-format=pbp   veripb --cnf F PROOF       ("s VERIFIED UNSATISFIABLE")
  UNSAT, proof-format=drat  drat-trim F PROOF          ("s VERIFIED")
  UNSAT, no proof kept      "no certificate"
  SAT                       the model (the job's v-lines) satisfies every clause

    tools/gbd/check_certs.py --dir RUN [--jobs 8] [--timeout 5000]

Writes RUN/certs.jsonl (one row per answer, rewritten on each call) and prints
one line per answer and the totals.  veripb is found on PATH or in
~/.cargo/bin, drat-trim on PATH."""
import argparse
import json
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import duo  # noqa: E402  (load_results, find_xz, read_json)

VERIPB = shutil.which("veripb") or str(Path.home() / ".cargo" / "bin" / "veripb")
DRAT_TRIM = shutil.which("drat-trim") or "drat-trim"


def model_ok(cnf: Path, model_file: Path) -> str:
    lits = set()
    for line in open(model_file):
        if line.startswith("v "):
            lits.update(int(x) for x in line.split()[1:] if x != "0")
    if not lits:
        return "no model"
    if any(-x in lits for x in lits):
        return "rejected: the model sets a variable both ways"
    clause, n = [], 0
    with open(cnf) as f:
        for line in f:
            s = line.strip()
            if not s or s[0] in "cp":
                continue
            if s[0] == "%":
                break
            for tok in s.split():
                x = int(tok)
                if x == 0:
                    if not any(l in lits for l in clause):
                        return f"rejected: clause {n + 1} unsatisfied"
                    clause, n = [], n + 1
                else:
                    clause.append(x)
    return f"verified ({n} clauses)"


def check_one(row: dict, rec: dict, timeout: int) -> dict:
    out = dict(hash=row["hash"], name=row["name"], backend=row["backend"], result=row["result"],
               prover=row.get("prover"), proof_format=row.get("proof_format"), expected=row.get("expected"),
               time_s=row.get("time_s"), cert=row.get("cert"))
    cert = Path(row["cert"]) if row.get("cert") else None
    if cert is None or not cert.exists():
        out.update(check="no certificate", check_s=0.0)
        return out
    out["cert_bytes"] = cert.stat().st_size
    xz = duo.find_xz(rec)
    if xz is None:
        out.update(check="instance missing", check_s=0.0)
        return out
    with tempfile.TemporaryDirectory(prefix="certchk-") as td:
        cnf = Path(td) / "f.cnf"
        with open(cnf, "wb") as f:
            subprocess.run(["xz", "-dc", str(xz)], stdout=f, check=True)
        t0 = time.time()
        if row["result"] == "SAT":
            verdict = model_ok(cnf, cert)
        else:
            fmt = row.get("proof_format")
            if fmt == "pbp":
                cmd, ok_marker = [VERIPB, "--cnf", str(cnf), str(cert)], "s VERIFIED UNSATISFIABLE"
            elif fmt == "drat":
                cmd, ok_marker = [DRAT_TRIM, str(cnf), str(cert), "-t", str(timeout)], "s VERIFIED"
            else:
                out.update(check=f"no checker for proof-format={fmt}", check_s=0.0)
                return out
            try:
                p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout + 60)
                text = p.stdout + p.stderr
                if ok_marker in text:
                    verdict = "verified"
                else:
                    last = [l for l in text.strip().splitlines() if l.strip()][-1:] or ["no output"]
                    verdict = f"rejected: {last[0][:160]}"
            except subprocess.TimeoutExpired:
                verdict = "timeout"
        out.update(check=verdict, check_s=round(time.time() - t0, 3))
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--dir", required=True)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=5000, help="seconds per check")
    args = ap.parse_args()
    run = Path(args.dir).resolve()
    cfg = duo.read_json(run / "config.json", None)
    if cfg is None:
        sys.exit(f"{run}: no config.json")
    rows = [r for r in duo.load_results(run).values()
            if r["result"] in ("SAT", "UNSAT") and not r.get("reused_from") and not r.get("copied_from")]
    rows.sort(key=lambda r: (r["backend"], r["name"]))
    with ThreadPoolExecutor(args.jobs) as ex:
        res = list(ex.map(lambda r: check_one(r, cfg["records"][r["hash"]], args.timeout), rows))
    with open(run / "certs.jsonl", "w") as f:
        for r in res:
            f.write(json.dumps(r) + "\n")
    for r in res:
        print(f"{r['backend']:22} {r['result']:5} {str(r['prover']):10} {str(r['proof_format']):8} "
              f"{r['check'][:60]:60} {r['check_s']:8.3f} s  {r['name'][:60]}")
    ok = sum(r["check"].startswith("verified") for r in res)
    print(f"{ok} of {len(res)} answers verified "
          f"({sum(r['result'] == 'UNSAT' for r in res)} UNSAT, {sum(r['result'] == 'SAT' for r in res)} SAT)")
    sys.exit(0 if ok == len(res) else 1)


if __name__ == "__main__":
    main()

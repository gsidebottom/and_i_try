#!/usr/bin/env python3
"""Check the certificates a duo run kept (duo.py start --keep-certs).

Every answer a job of RUN decided itself (rows not taken from another backend
or another run) is checked outside the solver, against the instance as the
benchmark set has it, by every checker for its format.  It counts as
verified when all of them accept:

  SAT                       the model satisfies every clause (checked here), and gratchk sat
  UNSAT, proof-format=pbp   veripb                                   ("s VERIFIED UNSATISFIABLE")
  UNSAT, proof-format=drat  drat-trim, and gratgen then gratchk unsat ("s VERIFIED")
  UNSAT, proof-format=linp  linp_check (Lean) and linp_check_rs (Verus) ("s VERIFIED UNSAT")
  UNSAT, proof-format=esim  esim_check (Lean) and esim_check_rs (Verus) ("s VERIFIED UNSAT")
  UNSAT, no proof kept      "no certificate"

The solver names the format of each proof (proof-format=), and the check
runs the checkers for that format: one certifier per answer, chosen by the
answer.

    tools/gbd/check_certs.py --dir RUN [--jobs 4] [--timeout 45000] [--background] [--follow] [--threads N]

--background runs every checker under `taskpolicy -b`, on the efficiency
cores of Apple silicon, for checks beside a run that owns the performance
cores.  --threads N gives esim_check_rs N threads for its sweep, 0 one for
each processor; without it that sweep runs on one thread.  The Lean ESIM
checker runs its tasks on every core either way.  --follow checks the
answers as the run writes them, appending to RUN/certs.jsonl and skipping
those already there, until the scheduler has stopped and every answer is
checked; without it every answer is checked and RUN/certs.jsonl rewritten.
RUN/checkers.json records each checker's path and sha256, and the options
esim_check_rs was given.  Prints one line per answer and the totals."""
import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from typing import Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))
import duo  # noqa: E402  (load_results, find_xz, read_json, _pid_alive)


def _tool(name: str) -> Optional[str]:
    p = shutil.which(name) or str(Path.home() / ".cargo" / "bin" / name)
    return p if Path(p).exists() else None


def _local(path: Path) -> Optional[str]:
    return str(path) if path.exists() else None


TOOLS = {
    "veripb": _tool("veripb"),
    "drat-trim": _tool("drat-trim"),
    "gratgen": _tool("gratgen"),
    "gratchk": _tool("gratchk"),
    "linp_check": _local(REPO / "proof" / ".lake" / "build" / "bin" / "linp_check"),
    "esim_check": _local(REPO / "proof" / ".lake" / "build" / "bin" / "esim_check"),
    "linp_check_rs": _local(REPO / "verus" / "target" / "release" / "linp_check_rs"),
    "esim_check_rs": _local(REPO / "verus" / "target" / "release" / "esim_check_rs"),
}

# the checkers for each kind of answer, in the order they run
CHECKERS = {
    "SAT": ["model", "gratchk sat"],
    "pbp": ["veripb"],
    "drat": ["drat-trim", "gratgen+gratchk"],
    "linp": ["linp_check", "linp_check_rs"],
    "esim": ["esim_check", "esim_check_rs"],
}

BG: List[str] = []          # ["taskpolicy", "-b"] with --background
RS_THREADS: List[str] = []  # ["--threads", N] for esim_check_rs with --threads N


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


def is_binary(path: Path) -> bool:
    """Binary DRAT: bytes outside printable text in the first 4 KB."""
    with open(path, "rb") as f:
        head = f.read(4096)
    return any(b not in (9, 10, 13) and not 32 <= b < 127 for b in head)


def run_tool(cmd: List[str], ok_marker: str, timeout: int) -> str:
    try:
        p = subprocess.run(BG + cmd, capture_output=True, text=True, errors="replace", timeout=timeout + 60)
    except subprocess.TimeoutExpired:
        return "timeout"
    text = p.stdout + p.stderr
    if ok_marker in text:
        return "verified"
    last = [l for l in text.strip().splitlines() if l.strip()][-1:] or ["no output"]
    return f"rejected: {last[0][:160]}"


def run_checker(name: str, cnf: Path, cert: Path, td: Path, timeout: int) -> str:
    if name == "model":
        return model_ok(cnf, cert)
    if name == "gratchk sat":
        if TOOLS["gratchk"] is None:
            return "missing: gratchk"
        lits = td / "model.lits"
        with open(lits, "w") as out:
            for line in open(cert):
                if line.startswith("v "):
                    out.write(line[2:].strip() + " ")
            out.write("0\n")
        return run_tool([TOOLS["gratchk"], "sat", str(cnf), str(lits)], "s VERIFIED SAT", timeout)
    if name == "gratgen+gratchk":
        if TOOLS["gratgen"] is None or TOOLS["gratchk"] is None:
            return "missing: gratgen or gratchk"
        grat = td / "proof.grat"
        gen = [TOOLS["gratgen"], str(cnf), str(cert), "-o", str(grat), "--no-progress-bar"]
        if is_binary(cert):
            gen.append("-b")
        v = run_tool(gen, "s VERIFIED", timeout)
        if v != "verified":
            return f"gratgen {v}"
        return run_tool([TOOLS["gratchk"], "unsat", str(cnf), str(grat)], "s VERIFIED UNSAT", timeout)
    tool = TOOLS.get(name)
    if tool is None:
        return f"missing: {name}"
    if name == "veripb":
        return run_tool([tool, "--cnf", str(cnf), str(cert)], "s VERIFIED UNSATISFIABLE", timeout)
    if name == "drat-trim":
        return run_tool([tool, str(cnf), str(cert), "-t", str(timeout)], "s VERIFIED", timeout)
    opts = RS_THREADS if name == "esim_check_rs" else []
    return run_tool([tool] + opts + [str(cnf), str(cert)], "s VERIFIED UNSAT", timeout)


def overall(checks: Dict[str, dict]) -> str:
    vs = {k: v["verdict"] for k, v in checks.items()}
    ok = [k for k, v in vs.items() if v.startswith("verified")]
    bad = [k for k, v in vs.items() if v.startswith("rejected") or v.startswith("gratgen rejected")]
    if ok and bad:
        return "DISAGREE: " + ", ".join(f"{k} {vs[k][:60]}" for k in vs)
    if bad:
        return f"rejected by {bad[0]}: {vs[bad[0]][:120]}"
    if len(ok) == len(vs) and vs:
        return "verified"
    rest = [k for k in vs if k not in ok]
    return "unchecked: " + ", ".join(f"{k} {vs[k][:40]}" for k in rest)


def check_one(row: dict, rec: dict, timeout: int) -> dict:
    out = dict(hash=row["hash"], name=row["name"], backend=row["backend"], result=row["result"],
               prover=row.get("prover"), proof_format=row.get("proof_format"), expected=row.get("expected"),
               time_s=row.get("time_s"), cert=row.get("cert"), checks={})
    cert = Path(row["cert"]) if row.get("cert") else None
    if cert is None or not cert.exists():
        out.update(check="no certificate", check_s=0.0)
        return out
    out["cert_bytes"] = cert.stat().st_size
    kind = "SAT" if row["result"] == "SAT" else row.get("proof_format")
    names = CHECKERS.get(kind)
    if names is None:
        out.update(check=f"no checker for proof-format={kind}", check_s=0.0)
        return out
    xz = duo.find_xz(rec)
    if xz is None:
        out.update(check="instance missing", check_s=0.0)
        return out
    with tempfile.TemporaryDirectory(prefix="certchk-") as td:
        tdp = Path(td)
        cnf = tdp / "f.cnf"
        with open(cnf, "wb") as f:
            subprocess.run(["xz", "-dc", str(xz)], stdout=f, check=True)
        for name in names:
            t0 = time.time()
            verdict = run_checker(name, cnf, cert, tdp, timeout)
            out["checks"][name] = dict(verdict=verdict, s=round(time.time() - t0, 3))
    out["check"] = overall(out["checks"])
    out["check_s"] = round(sum(c["s"] for c in out["checks"].values()), 3)
    return out


def key(r: dict) -> Tuple[str, str, Optional[str]]:
    return (r["hash"], r["backend"], r.get("cert"))


def candidates(run: Path) -> List[dict]:
    rows = [r for r in duo.load_results(run).values()
            if r["result"] in ("SAT", "UNSAT") and not r.get("reused_from") and not r.get("copied_from")]
    rows.sort(key=lambda r: (r["backend"], r["name"]))
    return rows


def show(r: dict) -> None:
    print(f"{r['backend']:22} {r['result']:5} {str(r['prover']):10} {str(r['proof_format']):8} "
          f"{r['check'][:60]:60} {r['check_s']:8.3f} s  {r['name'][:60]}", flush=True)


def scheduler_alive(run: Path) -> bool:
    st = duo.read_json(run / "state.json", {})
    return bool(st.get("pid")) and duo._pid_alive(st["pid"]) and time.time() - st.get("heartbeat", 0) < 120


def record_tools(run: Path) -> None:
    info = {}
    for name, path in TOOLS.items():
        if path:
            info[name] = dict(path=path, sha256=hashlib.sha256(Path(path).read_bytes()).hexdigest())
        else:
            info[name] = None
    info["background"] = bool(BG)
    info["esim_check_rs_options"] = RS_THREADS
    (run / "checkers.json").write_text(json.dumps(info, indent=1) + "\n")


def follow(run: Path, cfg: dict, jobs: int, timeout: int) -> List[dict]:
    path = run / "certs.jsonl"
    done: Dict[tuple, dict] = {}
    if path.exists():
        for line in open(path):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            done[key(r)] = r
    lock = threading.Lock()
    inflight = {}
    with ThreadPoolExecutor(jobs) as ex:
        while True:
            for r in candidates(run):
                k = key(r)
                if k not in done and k not in {key(x) for x in inflight.values()}:
                    fut = ex.submit(check_one, r, cfg["records"][r["hash"]], timeout)
                    inflight[fut] = r
            if inflight:
                finished, _ = wait(list(inflight), timeout=30, return_when=FIRST_COMPLETED)
                for fut in finished:
                    inflight.pop(fut)
                    res = fut.result()
                    with lock, open(path, "a") as f:
                        f.write(json.dumps(res) + "\n")
                    done[key(res)] = res
                    show(res)
            elif not scheduler_alive(run):
                break
            else:
                time.sleep(30)
    return list(done.values())


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--dir", required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=45000, help="seconds per checker")
    ap.add_argument("--background", action="store_true", help="checkers under taskpolicy -b (efficiency cores)")
    ap.add_argument("--follow", action="store_true", help="check answers as the run writes them, until it ends")
    ap.add_argument("--threads", type=int, help="threads for esim_check_rs's sweep; 0 is one for each processor")
    args = ap.parse_args()
    if args.background:
        BG[:] = ["taskpolicy", "-b"]
    if args.threads is not None:
        RS_THREADS[:] = ["--threads", str(args.threads)]
    run = Path(args.dir).resolve()
    cfg = duo.read_json(run / "config.json", None)
    if cfg is None:
        sys.exit(f"{run}: no config.json")
    record_tools(run)
    if args.follow:
        res = follow(run, cfg, args.jobs, args.timeout)
    else:
        rows = candidates(run)
        with ThreadPoolExecutor(args.jobs) as ex:
            res = list(ex.map(lambda r: check_one(r, cfg["records"][r["hash"]], args.timeout), rows))
        with open(run / "certs.jsonl", "w") as f:
            for r in res:
                f.write(json.dumps(r) + "\n")
        for r in res:
            show(r)
    ok = sum(r["check"] == "verified" for r in res)
    print(f"{ok} of {len(res)} answers verified by every checker for their format "
          f"({sum(r['result'] == 'UNSAT' for r in res)} UNSAT, {sum(r['result'] == 'SAT' for r in res)} SAT)")
    sys.exit(0 if ok == len(res) else 1)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Runs of the solver on named instances under several configurations, with the cost of each run.

usage: measure.py CONFIGS.json HASHES.txt WORK_DIR OUT.jsonl BINARY=PATH [BINARY=PATH ...]

CONFIGS.json is a list of configurations, each {"name", "binary", "args", "env"}; a
configuration names its binary, and the command line says where each named binary is. HASHES.txt
has one instance hash at the start of each line. Each instance is unpacked once into WORK_DIR and run
once in every configuration, as

    /usr/bin/time -l BINARY ARGS --proof WORK_DIR/p.pbp < WORK_DIR/in.cnf

with the configuration's environment variables added. The configuration that runs first changes
from instance to instance. One record an instance; a hash that OUT.jsonl already holds is
skipped, so the same command resumes a stopped run.

The record of a run has the answer, what the tactics logged (the patterns of ab.py in
../recognisers_2026-12-23, which also finds the instance files), the proof's size and SHA-256,
and from `time -l` the instructions retired, the cycles, the processor time and the peak memory.
A process at low priority moves between cores of two speeds and waits for the others, so the
instructions measure its work and the seconds do not.

A configuration with "proof": false runs without `--proof`: the solver then answers without a
proof file, and the XOR stage also propagates the variables that its elimination forces.

A configuration with "check": true also has its answer checked: veripb on the proof of an UNSAT
answer (verdict and seconds; a proof file with the SHA-256 of one already checked for the instance
takes that verdict), and the model of a SAT answer against every clause of the formula.

The runs of 24 December 2026 started it with `nice -n 19` and not under `taskpolicy -c utility`:
another session's jobs held every core, and a process at utility priority got 4% of a core.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "recognisers_2026-12-23"))
import ab  # noqa: E402

LOGGED = [
    ("prover", r"prover=(\S+)"),
    ("proof_format", r"proof-format=(\S+)"),
    ("cook_shape", r"Cook shape (.*?) in [0-9.]+ms"),
    ("xors", r"xor stage: (\d+) XOR\(s\)"),
    ("xors_in_refutation", r"\((\d+) XORs in refutation"),
    ("handoff_ms", r"engine hand-off at ([0-9.]+)ms"),
    ("answer_ms", r"c (?:UNSAT|SAT) in ([0-9.]+)ms"),
]
COUNTED = [
    ("instructions", r"(\d+)\s+instructions retired"),
    ("cycles", r"(\d+)\s+cycles elapsed"),
    ("peak_bytes", r"(\d+)\s+peak memory footprint"),
]


def veripb_verdict(cnf, proof):
    """veripb's verdict on the proof, and its seconds."""
    veripb = shutil.which("veripb") or os.path.expanduser("~/.cargo/bin/veripb")
    t0 = time.time()
    try:
        p = subprocess.run([veripb, "--cnf", cnf, proof], capture_output=True, timeout=3600)
        said = (p.stdout + p.stderr).decode(errors="replace")
        ok = p.returncode == 0 and "s VERIFIED UNSATISFIABLE" in said
    except subprocess.TimeoutExpired:
        said, ok = "veripb ran over 3600 s", False
    rec = {"veripb": "VERIFIED UNSATISFIABLE" if ok else "NOT VERIFIED", "veripb_s": round(time.time() - t0, 2)}
    if not ok:
        rec["veripb_said"] = said[-400:]
    return rec


def model_satisfies_every_clause(out, cnf):
    """The model of the solver's `v` lines against every clause of the formula."""
    model = {}
    for line in out.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                lit = int(tok)
                if lit:
                    model[abs(lit)] = lit > 0
    for line in open(cnf):
        if line[:1] in "pc" or not line.strip():
            continue
        lits = [int(t) for t in line.split() if t != "0"]
        if lits and not any(model.get(abs(l), False) == (l > 0) for l in lits):
            return False
    return True


def run(cfg, cnf, proof, checked):
    """One configuration on one formula; `checked` has veripb's verdicts on this formula's proofs."""
    if os.path.exists(proof):
        os.remove(proof)
    env = dict(os.environ)
    env.update(cfg.get("env", {}))
    try:
        with open(cnf, "rb") as f:
            p = subprocess.run(["/usr/bin/time", "-l", cfg["binary"]] + cfg["args"] + (["--proof", proof] if cfg.get("proof", True) else []),
                               stdin=f, capture_output=True, timeout=1200, env=env)
        out, err, code = p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace"), p.returncode
    except subprocess.TimeoutExpired:
        out, err, code = "", "harness timeout", -9
    rec = {"exit": code}
    s = [line for line in out.splitlines() if line.startswith("s ")]
    rec["answer"] = s[-1][2:] if s else "none"
    for key, pattern in LOGGED:
        m = re.search(pattern, err)
        if m:
            rec[key] = m.group(1)
    for key, pattern in COUNTED:
        m = re.search(pattern, err)
        rec[key] = int(m.group(1)) if m else None
    m = re.search(r"([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys", err)
    if m:
        rec["real_s"], rec["user_s"], rec["sys_s"] = (float(x) for x in m.groups())
    if os.path.exists(proof) and os.path.getsize(proof) > 0:
        h = hashlib.sha256()
        with open(proof, "rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
        rec["proof_bytes"], rec["proof_sha256"] = os.path.getsize(proof), h.hexdigest()
    else:
        rec["proof_bytes"] = 0
    if cfg.get("check"):
        if rec["answer"] == "UNSATISFIABLE" and rec["proof_bytes"] > 0:
            sha = rec["proof_sha256"]
            if sha not in checked:
                checked[sha] = veripb_verdict(cnf, proof)
            rec.update(checked[sha])
        elif rec["answer"] == "UNSATISFIABLE":
            rec["veripb"] = "no proof to check"
        elif rec["answer"] == "SATISFIABLE":
            rec["model_satisfies_every_clause"] = model_satisfies_every_clause(out, cnf)
    return rec


def main():
    configs = json.load(open(sys.argv[1]))
    hashes = [line.split()[0] for line in open(sys.argv[2]) if line.strip()]
    work, out_path = sys.argv[3:5]
    binaries = dict(arg.split("=", 1) for arg in sys.argv[5:])
    for cfg in configs:
        cfg["binary"] = binaries[cfg["binary"]]
        if not os.access(cfg["binary"], os.X_OK):
            sys.exit(f"no such program: {cfg['binary']}")
    os.makedirs(work, exist_ok=True)
    cnf, proof = os.path.join(work, "in.cnf"), os.path.join(work, "p.pbp")
    rows = {r["hash"]: r for r in ab.instances()}
    done = {json.loads(line)["hash"] for line in open(out_path)} if os.path.exists(out_path) else set()
    with open(out_path, "a") as out:
        for n, h in enumerate(hashes):
            if h in done:
                continue
            row = rows[h]
            with open(cnf, "wb") as f:
                subprocess.run(["xz", "-dc", row["xz_path"]], stdout=f, check=True)
            k = n % len(configs)
            rec = {"hash": h, "name": row["name"], "family": row["family"], "status": row["status"],
                   "lists": row["lists"], "first": configs[k]["name"], "runs": {}}
            checked = {}
            for cfg in configs[k:] + configs[:k]:
                rec["runs"][cfg["name"]] = run(cfg, cnf, proof, checked)
            out.write(json.dumps(rec) + "\n")
            out.flush()
            cells = []
            for cfg in configs:
                r = rec["runs"][cfg["name"]]
                billions = "none" if r["instructions"] is None else f"{r['instructions'] / 1e9:.3f}"
                said = r.get("veripb") or {True: "model ok", False: "MODEL FAILS"}.get(r.get("model_satisfies_every_clause"), "")
                cells.append(f"{cfg['name']} {r['answer'][:5]} {billions} {said}".rstrip())
            print(f"{row['name'][:40].ljust(40)} " + "; ".join(cells), flush=True)
    for path in (cnf, proof):
        if os.path.exists(path):
            os.remove(path)
    print("end", flush=True)


if __name__ == "__main__":
    main()

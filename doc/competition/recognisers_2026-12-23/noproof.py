#!/usr/bin/env python3
"""The two builds WITHOUT a proof asked for, on the instances where the recognisers take part.

usage: noproof.py OLD_SAT NEW_SAT AB.jsonl WORK_DIR OUT.jsonl

ab.py always asks for a proof. Without one the XOR stage does more on a formula that is not all
XORs: it propagates the units that the elimination forces and can answer from them, and no proof
file stands behind the answer. The recognisers can change that path only where they take part,
so this runs the instances of AB.jsonl where the new build recovers more XORs than the old one
or gives another answer, as

    sat -b hydra_star_satsuma --cook --xor --stop-at-fallthrough -t 300

and records each build's answer next to the list status. A hash that OUT.jsonl holds is skipped.
"""
import json
import os
import re
import subprocess
import sys

import ab


def run(binary, cnf, extra=()):
    """One build on one formula, with `extra` arguments; a model is checked against every clause."""
    with open(cnf, "rb") as f:
        p = subprocess.run([binary] + ab.ARGS + list(extra), stdin=f, capture_output=True, timeout=900)
    out, err = p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")
    s = [line for line in out.splitlines() if line.startswith("s ")]
    rec = {"answer": s[-1][2:] if s else "none", "exit": p.returncode}
    for key, pattern in [("prover", r"prover=(\S+)"), ("proof_format", r"proof-format=(\S+)"),
                         ("xors", r"xor stage: (\d+) XOR\(s\)"), ("xor_line", r"(xor stage: [^\n]*)")]:
        m = re.search(pattern, err)
        if m:
            rec[key] = m.group(1)
    if rec["answer"] == "SATISFIABLE":
        # the model against every clause of the formula
        model = {}
        for line in out.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    lit = int(tok)
                    if lit:
                        model[abs(lit)] = lit > 0
        ok = True
        for line in open(cnf):
            if line[:1] in "pc" or not line.strip():
                continue
            lits = [int(t) for t in line.split() if t != "0"]
            if lits and not any(model.get(abs(l), False) == (l > 0) for l in lits):
                ok = False
                break
        rec["model_satisfies_every_clause"] = ok
    return rec


def main():
    old, new, ab_path, work, out_path = sys.argv[1:6]
    recs = [d for d in map(json.loads, open(ab_path)) if "new" in d]
    todo = [d for d in recs if d["old"]["answer"] != d["new"]["answer"]
            or int(d["new"].get("xors", 0)) > int(d["old"].get("xors", 0))]
    paths = {r["hash"]: r["xz_path"] for r in ab.instances()}
    os.makedirs(work, exist_ok=True)
    cnf = os.path.join(work, "np.cnf")
    done = {json.loads(line)["hash"] for line in open(out_path)} if os.path.exists(out_path) else set()
    with open(out_path, "a") as out:
        for d in todo:
            if d["hash"] in done:
                continue
            with open(cnf, "wb") as f:
                subprocess.run(["xz", "-dc", paths[d["hash"]]], stdout=f, check=True)
            rec = {"hash": d["hash"], "name": d["name"], "family": d["family"], "status": d["status"],
                   "with_proof": {"old": d["old"]["answer"], "new": d["new"]["answer"]},
                   "old": run(old, cnf), "new": run(new, cnf)}
            out.write(json.dumps(rec) + "\n")
            out.flush()
    if os.path.exists(cnf):
        os.remove(cnf)
    rows = [json.loads(line) for line in open(out_path)]
    print(f"{len(rows)} instances run without a proof asked for")
    cross = {}
    for r in rows:
        key = (r["old"]["answer"], r["new"]["answer"], r["status"], r["new"].get("prover", "-"), r["new"].get("proof_format", "-"))
        cross[key] = cross.get(key, 0) + 1
    for key, count in sorted(cross.items()):
        print(f"  old {key[0]:14} new {key[1]:14} list status {key[2]:8} new prover {key[3]:8} proof-format {key[4]:6} {count}")
    wrong = [r for r in rows for arm in ("old", "new")
             if (r[arm]["answer"], r["status"]) in (("UNSATISFIABLE", "SAT"), ("SATISFIABLE", "UNSAT"))
             or r[arm].get("model_satisfies_every_clause") is False]
    print(f"  answers against the list status, or a model that fails a clause: {len(wrong)}")
    differ = [r for r in rows if r["new"]["answer"] != r["with_proof"]["new"]]
    print(f"  the new build answers otherwise than with a proof asked for: {len(differ)}")
    for r in differ:
        print(f"    {r['name'][:60]}: with a proof {r['with_proof']['new']}, without {r['new']['answer']} ({r['new'].get('xor_line', '')[:90]})")


if __name__ == "__main__":
    main()

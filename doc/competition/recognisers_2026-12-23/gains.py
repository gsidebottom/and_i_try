#!/usr/bin/env python3
"""What the new answers of ab.py's records are worth: each instance that the new build answers
and the old build does not, next to its result in our two full runs.

usage: gains.py AB.jsonl [CHECKS.jsonl]

The full runs: `hydra_star_satsuma` on the scored 2026 list (../main_2026_scored_star_full2) and
`hydra_circuit_satsuma` on the anniversary 2022 list in October, both with 5,000 s an instance.
An instance that a full run decided gets no new verdict from a recogniser, only another prover.
"""
import collections
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    recs = [d for d in map(json.loads, open(sys.argv[1])) if "new" in d]
    checks = {d["hash"]: d for d in map(json.loads, open(sys.argv[2]))} if len(sys.argv) > 2 else {}
    scored = {}
    for line in open(os.path.join(HERE, "..", "main_2026_scored_star_full2", "results.jsonl")):
        d = json.loads(line)
        if d["backend"] == "hydra_star_satsuma":
            scored[d["hash"]] = d
    october = {d["hash"]: d for d in json.load(open(os.path.join(
        HERE, "..", "competition-benchmark_anni_2022_5000_hydra_circuit_satsuma.json")))["results"]}

    gained = [d for d in recs if d["old"]["answer"] == "UNKNOWN" and d["new"]["answer"] != "UNKNOWN"]
    groups = collections.defaultdict(list)
    for d in gained:
        earlier = [(tag, run[d["hash"]]) for tag, run in (("scored", scored), ("anni", october)) if d["hash"] in run]
        decided = [(tag, r) for tag, r in earlier if r["result"] in ("SAT", "UNSAT")]
        d["earlier"] = earlier
        d["decided"] = decided
        groups[(d["family"], d["new"].get("prover", "?"), "decided before" if decided else "new verdict")].append(d)

    print(f"{len(gained)} instances that the new build answers and the old build does not")
    for kind in ("new verdict", "decided before"):
        ds = [d for key, group in groups.items() if key[2] == kind for d in group]
        lists = collections.Counter(tag for d in ds for tag in d["lists"])
        ok = sum(1 for d in ds if checks.get(d["hash"], {}).get("veripb") == "VERIFIED UNSATISFIABLE")
        print(f"\n{kind}: {len(ds)} ({dict(lists)}); proofs verified by veripb: {ok} of {len(ds)}")
        for (family, prover, k), group in sorted(groups.items(), key=lambda kv: str(kv[0])):
            if k != kind:
                continue
            times = [r["time_s"] for d in group for tag, r in d["decided"]]
            was = f"; full runs decided them in {min(times):.2f} to {max(times):.2f} s" if times else ""
            lists = collections.Counter(tag for d in group for tag in d["lists"])
            status = collections.Counter(d["status"] for d in group)
            ms = [float(d["new"]["answer_ms"]) for d in group if "answer_ms" in d["new"]]
            size = [d["new"]["proof_bytes"] for d in group]
            print(f"  {family}, {prover}: {len(group)} ({dict(lists)}), list status {dict(status)}; "
                  f"answer in {min(ms):.1f} to {max(ms):.1f} ms; proof {min(size)} to {max(size)} bytes{was}")
            for d in sorted(group, key=lambda d: d["name"]):
                before = ", ".join(f"{tag} {r['result']} {r['time_s']:.1f} s {r.get('prover') or r.get('pb_proof_prover') or ''}".strip()
                                   for tag, r in d["earlier"])
                shape = d["new"].get("cook_shape") or (d["new"].get("xors_in_refutation", "?") + " XORs in the refutation")
                print(f"    {d['name'][:44].ljust(44)} {shape[:44].ljust(44)} before: {before}")


if __name__ == "__main__":
    main()

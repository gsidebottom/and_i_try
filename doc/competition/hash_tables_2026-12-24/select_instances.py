#!/usr/bin/env python3
"""The instances of the two measurements of 24 December 2026: one line each, the hash first.

usage: select_instances.py order N
       select_instances.py heavy N
       select_instances.py sample K
       select_instances.py hashing N

order: the instances on which the order of the XORs can change the proof or the work.
- Every instance that the XOR stage answers in ../recognisers_2026-12-23/ab_2026-12-23.jsonl
  (the build with the recognisers): its proof or its model comes from the stage.
- The N instances with XORs and no answer on which the stage took most processor time. The
  record has the stage's elapsed time and the run's elapsed and processor time, so the stage's
  processor time is estimated as cpu_s * xor_ms / (1000 * wall_s).

heavy: the second part of `order N` alone.

sample: every K-th of the instances with XORs and no answer, in the order of the records (the
smallest file first): the instances on which the stage does its work and decides nothing.

hashing: the N instances of the scored 2026 list on which the solver took most time before the
engine started, from ../main_2026_scored_star_full2/fallthrough.jsonl (prefix_s), and the two
instances that the sim tactic answers in under 20 s and took longest on (results.jsonl there).
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def records(*path):
    return [json.loads(line) for line in open(os.path.join(HERE, "..", *path))]


def main():
    what, n = sys.argv[1], int(sys.argv[2])
    if what in ("order", "heavy"):
        ab = [d for d in records("recognisers_2026-12-23", "ab_2026-12-23.jsonl") if "skipped" not in d]
        for d in ab:
            if what == "order" and d["new"].get("prover") == "xor":
                print(d["hash"], d["name"], "answered:", d["new"]["answer"])
        rest = [d for d in ab if d["new"]["answer"] == "UNKNOWN" and d["new"].get("xor_ms") and d["new"]["wall_s"] > 0]
        cost = lambda d: d["new"]["cpu_s"] * float(d["new"]["xor_ms"]) / (1000 * d["new"]["wall_s"])
        for d in sorted(rest, key=cost, reverse=True)[:n]:
            print(d["hash"], d["name"], f"stage_cpu_s: {cost(d):.2f}", "xors:", d["new"].get("xors"))
    elif what == "sample":
        ab = [d for d in records("recognisers_2026-12-23", "ab_2026-12-23.jsonl") if "skipped" not in d]
        rest = [d for d in ab if d["new"]["answer"] == "UNKNOWN" and int(d["new"].get("xors") or 0) > 0]
        for d in rest[n - 1::n]:
            print(d["hash"], d["name"], "xors:", d["new"]["xors"])
    elif what == "hashing":
        names = {d["hash"]: d["name"] for d in records("main_2026_scored_star_full2", "results.jsonl")}
        scan = records("main_2026_scored_star_full2", "fallthrough.jsonl")
        for d in sorted(scan, key=lambda d: d["prefix_s"], reverse=True)[:n]:
            print(d["hash"], names.get(d["hash"], "?"), "prefix_s:", d["prefix_s"])
        sim = [d for d in records("main_2026_scored_star_full2", "results.jsonl")
               if d["backend"] == "hydra_star_satsuma" and d["prover"] == "sim" and d["time_s"] < 20]
        for d in sorted(sim, key=lambda d: d["time_s"], reverse=True)[:2]:
            print(d["hash"], d["name"], "sim_s:", d["time_s"])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()

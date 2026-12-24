#!/usr/bin/env python3
"""Tables from ab.py's and check.py's records.

usage: report.py AB.jsonl [CHECKS.jsonl [SIZES.jsonl]]

SIZES.jsonl has one record with "hash" and "m" (clauses) for each instance, as for ab.py. With it
the cost is also given by the number of clauses.
"""
import collections
import json
import sys


def ms(rec, *keys):
    """The first of the logged times that the run has, in ms."""
    for k in keys:
        if k in rec:
            return float(rec[k])
    return None


def main():
    recs = [json.loads(line) for line in open(sys.argv[1])]
    checks = {d["hash"]: d for d in map(json.loads, open(sys.argv[2]))} if len(sys.argv) > 2 else {}
    ran = [d for d in recs if "new" in d]
    print(f"{len(recs)} instances: {len(ran)} run by both builds, {len(recs) - len(ran)} skipped")
    for why, count in collections.Counter(d["skipped"].split(":")[-1].strip() if "clauses" in d["skipped"] else d["skipped"]
                                          for d in recs if "skipped" in d).items():
        print(f"  skipped, {why}: {count}")

    print("\nAnswers, old build against new build")
    cross = collections.Counter((d["old"]["answer"], d["new"]["answer"]) for d in ran)
    for (o, n), count in sorted(cross.items()):
        print(f"  old {o:14} new {n:14} {count}")

    changed = [d for d in ran if d["old"]["answer"] != d["new"]["answer"]]
    print(f"\n{len(changed)} instances with a different answer")
    lost = [d for d in changed if d["old"]["answer"] in ("UNSATISFIABLE", "SATISFIABLE")]
    print(f"  the old build answers and the new build answers otherwise: {len(lost)}")
    for d in lost:
        print(f"    {d['name'][:70]}: old {d['old']['answer']}, new {d['new']['answer']}")
    gained = [d for d in changed if d not in lost]
    by_status = collections.Counter((d["new"]["answer"], d["status"]) for d in gained)
    for (answer, status), count in sorted(by_status.items()):
        print(f"  new {answer}, list status {status}: {count}")
    against = [d for d in ran for arm in ("old", "new")
               if (d[arm]["answer"], d["status"]) in (("UNSATISFIABLE", "SAT"), ("SATISFIABLE", "UNSAT"))]
    print(f"  answers against the list status, either build: {len(against)}")
    for d in against:
        print(f"    {d['name'][:70]}: status {d['status']}, old {d['old']['answer']}, new {d['new']['answer']}")

    print("\nNew answers by family and prover")
    groups = collections.defaultdict(list)
    for d in gained:
        groups[(d["family"], d["new"].get("prover", "?"), d["new"]["answer"])].append(d)
    for (family, prover, answer), ds in sorted(groups.items(), key=lambda kv: str(kv[0])):
        t = [ms(d["new"], "answer_ms") for d in ds]
        t = [x for x in t if x is not None]
        verified = sum(1 for d in ds if checks.get(d["hash"], {}).get("veripb") == "VERIFIED UNSATISFIABLE")
        lists = collections.Counter(tag for d in ds for tag in d["lists"])
        print(f"  {family}, {prover}, {answer}: {len(ds)} ({dict(lists)}); answer in {min(t):.1f} to {max(t):.1f} ms; "
              f"proofs verified by veripb: {verified} of {len(ds)}")
    for d in gained:
        c = checks.get(d["hash"], {})
        print(f"    {d['name'][:56].ljust(56)} {d['status']:8} {d['new'].get('cook_shape', '') or (d['new'].get('xors_in_refutation', '?') + ' XORs')}"
              f"  proof {d['new']['proof_bytes']} B  veripb: {c.get('veripb', 'not checked')} {c.get('seconds', '')}")

    print("\nWhere the new build recovers more XORs (the answer is the same)")
    more = [d for d in ran if d not in changed and int(d["new"].get("xors", 0)) > int(d["old"].get("xors", 0))]
    print(f"  {len(more)} instances")
    for d in sorted(more, key=lambda d: -int(d["new"].get("xors", 0)))[:25]:
        print(f"    {d['name'][:56].ljust(56)} {d['family'] or '':22} XORs {d['old'].get('xors', 0)} -> {d['new']['xors']}; "
              f"stage {d['old'].get('xor_ms', '?')} -> {d['new'].get('xor_ms', '?')} ms")
    fewer = [d for d in ran if d not in changed and int(d["new"].get("xors", 0)) < int(d["old"].get("xors", 0))]
    print(f"  instances where the new build recovers fewer: {len(fewer)}")

    # CPU seconds, not wall clock: at utility priority a run waits for a core for most of its
    # wall clock. A single difference is still not a measurement, because a process moves
    # between cores of two speeds; the builds alternate in running first, so the sums compare,
    # and remeasure.py repeats the instances with the largest differences.
    print("\nCost: CPU seconds of the whole process, instances with the same answer")
    changed_hashes = {d["hash"] for d in changed}
    same = [d for d in ran if d["hash"] not in changed_hashes]
    co, cn = sum(d["old"]["cpu_s"] for d in same), sum(d["new"]["cpu_s"] for d in same)
    print(f"  all {len(same)}: old {co:.1f} s, new {cn:.1f} s ({cn / co:.3f} of old)")
    for first in ("old", "new"):
        sub = [d for d in same if d["first"] == first]
        o, n = sum(d["old"]["cpu_s"] for d in sub), sum(d["new"]["cpu_s"] for d in sub)
        print(f"  the {len(sub)} where the {first} build ran first: old {o:.1f} s, new {n:.1f} s ({n / o:.3f} of old)")
    # by the length of the old build's run, with the standard error of each summed difference
    # (the spread of the single differences times the root of their number)
    low = 0.0
    for high in (0.2, 1.0, 3.0, float("inf")):
        sub = [d for d in same if low <= d["old"]["cpu_s"] < high]
        if len(sub) > 1:
            o, n = sum(d["old"]["cpu_s"] for d in sub), sum(d["new"]["cpu_s"] for d in sub)
            mean = (n - o) / len(sub)
            spread = (sum((d["new"]["cpu_s"] - d["old"]["cpu_s"] - mean) ** 2 for d in sub) / (len(sub) - 1)) ** 0.5
            print(f"  the {len(sub)} where the old build takes {low:g} to {high:g} s: old {o:.1f} s, new {n:.1f} s ({n / o:.3f} of old), "
                  f"{n - o:.1f} s more, standard error {spread * len(sub) ** 0.5:.1f} s")
        low = high
    if len(sys.argv) > 3:
        m = {d["hash"]: d.get("m") for d in map(json.loads, open(sys.argv[3]))}
        low = 0
        for high in (10_000, 100_000, 300_000, 1_000_000, 2_000_000, 5_100_001):
            sub = [d for d in same if m.get(d["hash"]) is not None and low <= m[d["hash"]] < high]
            o, n = sum(d["old"]["cpu_s"] for d in sub), sum(d["new"]["cpu_s"] for d in sub)
            if sub:
                print(f"  the {len(sub)} of {low} to {high - 1} clauses: old {o:.1f} s, new {n:.1f} s ({n / o:.3f} of old), "
                      f"{1000 * (n - o) / len(sub):.1f} ms more an instance")
            low = high
        print(f"  without a clause count: {sum(1 for d in same if m.get(d['hash']) is None)}")
    with_xors = [d for d in same if int(d["new"].get("xors", 0)) > int(d["old"].get("xors", 0))]
    o, n = sum(d["old"]["cpu_s"] for d in with_xors), sum(d["new"]["cpu_s"] for d in with_xors)
    if with_xors:
        print(f"  the {len(with_xors)} where the new build recovers more XORs: old {o:.1f} s, new {n:.1f} s ({n / o:.3f} of old)")
    for label, a, b in [("new build higher", "old", "new"), ("old build higher", "new", "old")]:
        far = sorted((d for d in same if d[b]["cpu_s"] - d[a]["cpu_s"] > 0.2 and d[b]["cpu_s"] > 1.2 * d[a]["cpu_s"]),
                     key=lambda d: d[a]["cpu_s"] - d[b]["cpu_s"])
        print(f"  {label} by more than 0.2 s and 20%: {len(far)}")
        for d in far[:12]:
            print(f"    {d['hash']} {d['name'][:44].ljust(44)} old {d['old']['cpu_s']:7.2f} s  new {d['new']['cpu_s']:7.2f} s  "
                  f"(ran first: {d['first']}; XORs {d['old'].get('xors', 0)} -> {d['new'].get('xors', 0)})")
    slowest = max(same, key=lambda d: max(d["old"]["wall_s"], d["new"]["wall_s"]))
    print(f"  longest run: {max(slowest['old']['wall_s'], slowest['new']['wall_s']):.0f} s of wall clock ({slowest['name'][:50]}); the limit is 300 s")
    odd = [d for d in ran for arm in ("old", "new") if d[arm]["exit"] not in (0, 10, 20) or d[arm]["answer"] == "none" or d[arm].get("no_proof")]
    print(f"\nRuns that ended otherwise than with an answer line: {len(odd)}")
    for d in odd[:20]:
        print(f"    {d['name'][:60]}: old exit {d['old']['exit']} {d['old']['answer']}, new exit {d['new']['exit']} {d['new']['answer']}")


if __name__ == "__main__":
    main()

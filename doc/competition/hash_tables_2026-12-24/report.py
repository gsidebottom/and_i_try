#!/usr/bin/env python3
"""Tables from the records of measure.py.

usage: report.py order ORDER.jsonl [ORDER_MIX.jsonl]
       report.py hashing HASHING.jsonl
       report.py compare COMPARE.jsonl
       report.py noproof NOPROOF.jsonl COMPARE.jsonl
       report.py sample SAMPLE.jsonl

order: the four orders of configs_order.json, and the scrambled order of configs_order_mix.json
where ORDER_MIX.jsonl has the instance. For the instances with an answer: whether the answers
agree, how many instances get two different proof files from the two runs in the hash table's
order, and the size of the proofs in each order. For all instances: the instructions in each
order against the lower of the two runs in the hash table's order.

hashing: the two builds of configs_hashing.json: instructions, cycles and processor seconds, each
as a sum and as the ratio fx / std of every instance.

compare: the build before the fixed order (two runs) and the build with it (two runs), as
configs_compare.json: answers, veripb's verdicts, models, and whether a build writes one proof
file for one formula.

sample: the two builds of configs_sample.json on the sample of instances with XORs and no
answer: the answers, the number of XORs, and the instructions.

noproof: the runs of configs_noproof.json, without a proof asked for: the answers of the three
runs, against each other and against the answers of COMPARE.jsonl, and the models.
"""
import collections
import json
import statistics
import sys


def load(path):
    return [json.loads(line) for line in open(path)]


def ratio_line(label, ratios):
    r = sorted(ratios)
    if not r:
        return f"  {label}: none"
    return (f"  {label}: n {len(r)}, least {r[0]:.3f}, median {statistics.median(r):.3f}, "
            f"greatest {r[-1]:.3f}, within 1% of 1: {sum(1 for x in r if 0.99 <= x <= 1.01)}")


def order(recs, mix=None):
    names = ["hash_a", "hash_b", "file", "sorted"]
    if mix:
        by_hash = {d["hash"]: d["runs"]["mix"] for d in mix}
        recs = [d for d in recs if d["hash"] in by_hash]
        for d in recs:
            d["runs"]["mix"] = by_hash[d["hash"]]
        names.append("mix")
    fixed = names[2:]
    answered = [d for d in recs if d["runs"]["file"]["answer"] != "UNKNOWN"]
    rest = [d for d in recs if d["runs"]["file"]["answer"] == "UNKNOWN"]
    print(f"{len(recs)} instances: {len(answered)} with an answer, {len(rest)} without")
    disagree = [d["name"] for d in recs if len({d["runs"][n]["answer"] for n in names}) != 1]
    print(f"answers that differ between the runs of one instance: {len(disagree)} {disagree[:5]}")
    print("answers:", dict(collections.Counter(d["runs"]["file"]["answer"] for d in recs)))
    unsat = [d for d in answered if d["runs"]["file"]["answer"] == "UNSATISFIABLE"]
    two = sum(1 for d in unsat if d["runs"]["hash_a"].get("proof_sha256") != d["runs"]["hash_b"].get("proof_sha256"))
    print(f"\nthe {len(unsat)} refuted instances")
    print(f"  two runs in the hash table's order write two different proof files: {two}")
    for n in names:
        b = [d["runs"][n]["proof_bytes"] for d in unsat]
        x = [int(d["runs"][n].get("xors_in_refutation") or 0) for d in unsat]
        print(f"  {n:7} proofs {sum(b) / 1e6:9.2f} MB in all, greatest {max(b) / 1e6:7.2f} MB; XORs in the refutations {sum(x)}")
    for n in fixed:
        lo = hi = inside = 0
        for d in unsat:
            a, b, c = (d["runs"][k]["proof_bytes"] for k in ("hash_a", "hash_b", n))
            lo += c < min(a, b)
            hi += c > max(a, b)
            inside += min(a, b) <= c <= max(a, b)
        print(f"  {n:7} proof smaller than both hash-order proofs: {lo}, between or equal: {inside}, larger than both: {hi}")
    differ = [d for d in unsat if len({d["runs"][n]["proof_bytes"] for n in names}) > 1]
    print(f"  instances whose proof size differs between the runs: {len(differ)}")
    for d in sorted(differ, key=lambda d: -max(d["runs"][n]["proof_bytes"] for n in names))[:12]:
        print("    " + d["name"][:44].ljust(44) + " ".join(f"{n} {d['runs'][n]['proof_bytes']:>9}" for n in names))
    for title, group in (("instances with an answer", answered), ("instances without an answer", rest)):
        if not group:
            continue
        print(f"\ninstructions, {title} ({len(group)})")
        base = [min(d["runs"]["hash_a"]["instructions"], d["runs"]["hash_b"]["instructions"]) for d in group]
        spread = [max(d["runs"]["hash_a"]["instructions"], d["runs"]["hash_b"]["instructions"]) / b for d, b in zip(group, base)]
        print(ratio_line("the higher of the two hash-order runs / the lower", spread))
        for n in names:
            total = sum(d["runs"][n]["instructions"] for d in group)
            print(f"  {n:7} {total / 1e9:10.2f} billion in all")
        for n in fixed:
            print(ratio_line(f"{n} / the lower hash-order run", [d["runs"][n]["instructions"] / b for d, b in zip(group, base)]))
        worst = sorted(group, key=lambda d: -max(d["runs"][n]["instructions"] for n in fixed) / min(d["runs"]["hash_a"]["instructions"], d["runs"]["hash_b"]["instructions"]))[:8]
        for d in worst:
            b = min(d["runs"]["hash_a"]["instructions"], d["runs"]["hash_b"]["instructions"])
            print("    " + d["name"][:44].ljust(44) + " ".join(f"{n} {d['runs'][n]['instructions'] / b:.3f}" for n in names))


def hashing(recs):
    print(f"{len(recs)} instances")
    differ = [d["name"] for d in recs if d["runs"]["std"]["answer"] != d["runs"]["fx"]["answer"]]
    print(f"answers that differ between the builds: {len(differ)} {differ[:5]}")
    print("answers:", dict(collections.Counter(d["runs"]["std"]["answer"] for d in recs)))
    for key, unit, scale in (("instructions", "billion instructions", 1e9), ("cycles", "billion cycles", 1e9)):
        a = sum(d["runs"]["std"][key] for d in recs)
        b = sum(d["runs"]["fx"][key] for d in recs)
        print(f"{unit}: std {a / scale:.1f}, fx {b / scale:.1f}, fx / std {b / a:.3f}")
        print(ratio_line("fx / std by instance", [d["runs"]["fx"][key] / d["runs"]["std"][key] for d in recs]))
    for arm in ("std", "fx"):
        print(f"processor seconds, {arm}: {sum(d['runs'][arm]['user_s'] + d['runs'][arm]['sys_s'] for d in recs):.1f}")
    print("\nby instance: billions of instructions std, fx / std in instructions and in cycles")
    for d in sorted(recs, key=lambda d: d["runs"]["fx"]["instructions"] / d["runs"]["std"]["instructions"]):
        s, f = d["runs"]["std"], d["runs"]["fx"]
        print(f"  {d['name'][:46].ljust(46)} {s['instructions'] / 1e9:8.2f}  {f['instructions'] / s['instructions']:.3f}  {f['cycles'] / s['cycles']:.3f}  {s['answer'][:5]}")


def compare(recs):
    old, new = ("old_a", "old_b"), ("new_a", "new_b")
    print(f"{len(recs)} instances")
    print("answers of the build with the fixed order:", dict(collections.Counter(d["runs"]["new_a"]["answer"] for d in recs)))
    differ = [d["name"] for d in recs if len({d["runs"][n]["answer"] for n in old + new}) != 1]
    print(f"answers that differ between the four runs of one instance: {len(differ)} {differ[:5]}")
    unsat = [d for d in recs if d["runs"]["new_a"]["answer"] == "UNSATISFIABLE"]
    sat = [d for d in recs if d["runs"]["new_a"]["answer"] == "SATISFIABLE"]
    rest = [d for d in recs if d["runs"]["new_a"]["answer"] == "UNKNOWN"]
    if unsat:
        verdicts = collections.Counter(d["runs"][n].get("veripb") for d in unsat for n in old + new)
        print(f"veripb on the {4 * len(unsat)} proofs of the {len(unsat)} refuted instances: {dict(verdicts)}")
        for label, pair in (("before", old), ("with the fixed order", new)):
            one = sum(1 for d in unsat if d["runs"][pair[0]].get("proof_sha256") == d["runs"][pair[1]].get("proof_sha256"))
            b = [sum(d["runs"][n]["proof_bytes"] for d in unsat) / 1e6 for n in pair]
            x = [sum(int(d["runs"][n].get("xors_in_refutation") or 0) for d in unsat) for n in pair]
            v = [sum(d["runs"][n].get("veripb_s", 0) for d in unsat) for n in pair]
            print(f"  {label}: one proof file from both runs on {one} of {len(unsat)}; proofs {b[0]:.2f} and {b[1]:.2f} MB; "
                  f"XORs in the refutations {x[0]} and {x[1]}; veripb's seconds {v[0]:.1f} and {v[1]:.1f}")
        size = lambda d, n: d["runs"][n]["proof_bytes"]
        smaller = sum(1 for d in unsat if size(d, "new_a") < min(size(d, n) for n in old))
        larger = sum(1 for d in unsat if size(d, "new_a") > max(size(d, n) for n in old))
        print(f"  proof with the fixed order smaller than both proofs before: {smaller}, larger than both: {larger}")
    if sat:
        models = collections.Counter(d["runs"][n].get("model_satisfies_every_clause") for d in sat for n in old + new)
        print(f"the {4 * len(sat)} models of the {len(sat)} instances with a model satisfy every clause: {dict(models)}")
    for label, group in (("refuted", unsat), ("with a model", sat), ("without an answer", rest)):
        if not group:
            continue
        ins = lambda d, n: d["runs"][n]["instructions"]
        print(f"instructions, the {len(group)} instances {label}")
        print(ratio_line("before: the higher run / the lower", [max(ins(d, n) for n in old) / min(ins(d, n) for n in old) for d in group]))
        print(ratio_line("fixed order: the higher run / the lower", [max(ins(d, n) for n in new) / min(ins(d, n) for n in new) for d in group]))
        print(ratio_line("fixed order / before, the lower runs", [min(ins(d, n) for n in new) / min(ins(d, n) for n in old) for d in group]))
        print(f"  in all, the lower runs: before {sum(min(ins(d, n) for n in old) for d in group) / 1e9:.2f} billion, "
              f"fixed order {sum(min(ins(d, n) for n in new) for d in group) / 1e9:.2f} billion")
        if label == "without an answer":
            for d in sorted(group, key=lambda d: -min(ins(d, n) for n in new) / min(ins(d, n) for n in old))[:6]:
                print("    " + d["name"][:44].ljust(44) + " ".join(f"{n} {ins(d, n) / 1e9:.3f}" for n in old + new))


def noproof(recs, with_proof):
    names = ("old", "new_a", "new_b")
    print(f"{len(recs)} instances")
    print("answers of the build with the fixed order:", dict(collections.Counter(d["runs"]["new_a"]["answer"] for d in recs)))
    differ = [d["name"] for d in recs if len({d["runs"][n]["answer"] for n in names}) != 1]
    print(f"answers that differ between the three runs of one instance: {len(differ)} {differ[:5]}")
    asked = {d["hash"]: d["runs"]["new_a"]["answer"] for d in with_proof}
    other = [d["name"] for d in recs if d["runs"]["new_a"]["answer"] != asked.get(d["hash"])]
    print(f"answers that differ from the answer with a proof asked for: {len(other)} {other[:5]}")
    sat = [d for d in recs if d["runs"]["new_a"]["answer"] == "SATISFIABLE"]
    models = collections.Counter(d["runs"][n].get("model_satisfies_every_clause") for d in sat for n in names)
    print(f"the {3 * len(sat)} models of the {len(sat)} instances with a model satisfy every clause: {dict(models)}")
    print("proof formats named with an UNSAT answer:", dict(collections.Counter(d["runs"]["new_a"].get("proof_format") for d in recs if d["runs"]["new_a"]["answer"] == "UNSATISFIABLE")))
    ins = lambda d, n: d["runs"][n]["instructions"]
    print(ratio_line("instructions, fixed order: the higher run / the lower", [max(ins(d, "new_a"), ins(d, "new_b")) / min(ins(d, "new_a"), ins(d, "new_b")) for d in recs]))


def sample(recs):
    print(f"{len(recs)} instances")
    print("answers of the build with the fixed order:", dict(collections.Counter(d["runs"]["new"]["answer"] for d in recs)))
    differ = [d["name"] for d in recs if d["runs"]["old"]["answer"] != d["runs"]["new"]["answer"]]
    print(f"answers that differ between the builds: {len(differ)} {differ[:5]}")
    xors = [d["name"] for d in recs if d["runs"]["old"].get("xors") != d["runs"]["new"].get("xors")]
    print(f"instances with another number of XORs in the two builds: {len(xors)} {xors[:5]}")
    ins = lambda d, n: d["runs"][n]["instructions"]
    a, b = sum(ins(d, "old") for d in recs), sum(ins(d, "new") for d in recs)
    print(f"billion instructions: before {a / 1e9:.2f}, fixed order {b / 1e9:.2f}, fixed order / before {b / a:.4f}")
    print(ratio_line("fixed order / before by instance", [ins(d, "new") / ins(d, "old") for d in recs]))
    for lo, hi in ((0, 1e9), (1e9, 1e10), (1e10, 1e15)):
        g = [d for d in recs if lo <= ins(d, "old") < hi]
        if g:
            x, y = sum(ins(d, "old") for d in g), sum(ins(d, "new") for d in g)
            print(f"  runs of {lo / 1e9:g} to {hi / 1e9:g} billion instructions: {len(g)} instances, before {x / 1e9:.2f}, fixed order {y / 1e9:.2f}, ratio {y / x:.4f}")
    for d in sorted(recs, key=lambda d: -abs(ins(d, "new") - ins(d, "old")))[:6]:
        print("    " + d["name"][:44].ljust(44) + f" before {ins(d, 'old') / 1e9:8.3f}  fixed order {ins(d, 'new') / 1e9:8.3f}  XORs {d['runs']['new'].get('xors')}")


def main():
    # The least number of arguments of each mode, the program's name counted.
    least = {"order": 3, "hashing": 3, "compare": 3, "noproof": 4, "sample": 3}
    if len(sys.argv) < 2 or sys.argv[1] not in least or len(sys.argv) < least[sys.argv[1]]:
        sys.exit(__doc__)
    what, path = sys.argv[1:3]
    if what == "order":
        order(load(path), load(sys.argv[3]) if len(sys.argv) > 3 else None)
    elif what == "noproof":
        noproof(load(path), load(sys.argv[3]))
    else:
        {"hashing": hashing, "compare": compare, "sample": sample}[what](load(path))


if __name__ == "__main__":
    main()

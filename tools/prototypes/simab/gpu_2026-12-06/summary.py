# Summarize the timing runs: per instance and configuration the answers (which
# must agree), whether every UNSAT certificate is the same byte for byte, and the
# wall time of the tactic alone: median and range over the rounds.
# The certificates are files in BENCH_DIR/certs (not kept with the records);
# where they are missing the comparison is left out.
import json, os, sys, statistics, filecmp, collections
CERTS = os.path.join(os.environ.get("BENCH_DIR", os.path.dirname(os.path.abspath(__file__))), "certs")
runs = [json.loads(l) for f in sys.argv[1:] for l in open(f)]
by = collections.defaultdict(list)
for r in runs:
    by[(r["name"], r["cfg"])].append(r)
names = list(dict.fromkeys(r["name"] for r in runs))
cfgs = list(dict.fromkeys(r["cfg"] for r in runs))
bad = []
for n in names:
    answers = {r["answer"] for c in cfgs for r in by[(n, c)]}
    certs = [os.path.join(CERTS, os.path.basename(r["cert"])) for c in cfgs for r in by[(n, c)] if r.get("cert")]
    certs = [c for c in certs if os.path.exists(c)]
    same = all(filecmp.cmp(certs[0], c, shallow=False) for c in certs[1:]) if certs else None
    if len(answers - {"not"}) != 1 or same is False:
        bad.append((n, answers, same))
    row = [f"{n:18}", "/".join(sorted(answers)), f"certs {len(certs)} {'same' if same else ('-' if same is None else 'DIFFER')}"]
    for c in cfgs:
        rs = by[(n, c)]
        if not rs:
            continue
        w = [r["wall"] for r in rs if "wall" in r]
        if not w:
            row.append(f"{c}: {rs[0]['answer']}")
            continue
        s = f"{c}: {statistics.median(w):.3f} [{min(w):.3f}-{max(w):.3f}]"
        if c.startswith("gpu"):
            k = [r["compile"] for r in rs if "compile" in r]
            g = [r["gpu_s"] for r in rs if "gpu_s" in r]
            if k:
                s += f" kernel {statistics.median(k):.3f} gpu {statistics.median(g):.3f}"
        row.append(s)
    print("  ".join(row))
print("disagreements:", bad if bad else "none")

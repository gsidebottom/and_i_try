# The results table for doc/hydra_star.md: per instance the answer, the medians
# of the tactic's wall time on CPU 1 thread, CPU 10 threads and the GPU (cold
# compile), the GPU's kernel and sweep seconds, and the ratios.
import json, sys, statistics, collections
runs = [json.loads(l) for f in sys.argv[1:] for l in open(f)]
by = collections.defaultdict(list)
for r in runs:
    by[(r["name"], r["cfg"])].append(r)
names = list(dict.fromkeys(r["name"] for r in runs))
med = lambda xs: statistics.median(xs) if xs else None
def wall(n, c):
    return med([r["wall"] for r in by[(n, c)] if "wall" in r and r["answer"] in ("SAT", "UNSAT")])
def f(x, d=2):
    if x is None:
        return "-"
    return f"{x:,.{d}f}" if x < 100 else f"{x:,.0f}"
print("| instance | inputs | answer | CPU, 1 thread | CPU, 10 threads | GPU | of which kernel | of which on the GPU | 1 thread / GPU | 10 threads / GPU |")
print("|---|---|---|---|---|---|---|---|---|---|")
for n in names:
    rs = [r for c in ("cpu1", "cpu10", "gpu") for r in by[(n, c)]]
    if not by[(n, "gpu")]:
        continue
    ans = sorted({r["answer"] for r in rs if r["answer"] in ("SAT", "UNSAT")})
    import re
    m = re.search(r"inputs (\d+)", by[(n, "gpu")][0]["line"])
    c1, c10, g = wall(n, "cpu1"), wall(n, "cpu10"), wall(n, "gpu")
    k = med([r["compile"] for r in by[(n, "gpu")] if "compile" in r])
    gs = med([r["gpu_s"] for r in by[(n, "gpu")] if "gpu_s" in r])
    print(f"| {n} | {m.group(1) if m else '?'} | {'/'.join(ans)} | {f(c1)} | {f(c10)} | {f(g)} | {f(k)} | {f(gs)} | "
          f"{f(c1 / g, 1) if c1 and g else '-'} | {f(c10 / g, 1) if c10 and g else '-'} |")

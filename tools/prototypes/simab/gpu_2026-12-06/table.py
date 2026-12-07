# The results table for doc/hydra_star.md, "Timed on the scored list":
#
#   python3 table.py runs_cpu.jsonl runs_gpu.jsonl
#
# Per sweep the inputs, the answer, the medians of the tactic's wall time on
# one CPU thread, on ten CPU threads and on the GPU (first compile), the
# medians of the GPU's kernel seconds (generation and compile) and of its
# seconds on the GPU, the wall time of the one run with the kernel in macOS's
# cache (bench.py's gpu_cached: round 3, the salt of the round's GPU run), and
# the ratios of the CPU medians to the GPU median with the first compile.
# Seconds have no decimals from 100 s, one from 10 s and two below; the kernel
# seconds two; the ratio to one thread none and the ratio to ten threads one.
# Halves round up, from the records' three decimals.
import collections, json, re, statistics, sys
from decimal import Decimal, ROUND_HALF_UP

runs = [json.loads(l) for f in sys.argv[1:] for l in open(f)]
by = collections.defaultdict(list)
for r in runs:
    by[(r["name"], r["cfg"])].append(r)
names = list(dict.fromkeys(r["name"] for r in runs))
med = lambda xs: statistics.median(xs) if xs else None
answered = lambda n, c: [r for r in by[(n, c)] if r["answer"] in ("SAT", "UNSAT")]

def wall(n, c):
    return med([r["wall"] for r in answered(n, c) if "wall" in r])

def dec(x, d):
    return f"{Decimal(str(x)).quantize(Decimal(1).scaleb(-d), rounding=ROUND_HALF_UP):,}"

def secs(x):
    return "-" if x is None else dec(x, 0 if x >= 100 else 1 if x >= 10 else 2)

def over_limit(n, c):
    return by[(n, c)] and not answered(n, c) and all("work limit" in r["line"] for r in by[(n, c)])

print("| sweep | inputs | answer | CPU s, 1 thread | CPU s, 10 threads | GPU s | of which kernel | of which on the GPU "
      "| GPU s, cached kernel | 1 thread over GPU | 10 threads over GPU |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for n in names:
    if not by[(n, "gpu")]:
        continue
    rs = [r for c in ("cpu1", "cpu10", "gpu", "gpu_cached") for r in by[(n, c)]]
    ans = "/".join(sorted({r["answer"] for r in rs if r["answer"] in ("SAT", "UNSAT")}))
    m = re.search(r"inputs (\d+)", by[(n, "gpu")][0]["line"])
    c1, c10, g, cached = wall(n, "cpu1"), wall(n, "cpu10"), wall(n, "gpu"), wall(n, "gpu_cached")
    k = med([r["compile"] for r in answered(n, "gpu") if "compile" in r])
    gs = med([r["gpu_s"] for r in answered(n, "gpu") if "gpu_s" in r])
    cells = [n, m.group(1) if m else "?", ans,
             "over the limit" if over_limit(n, "cpu1") else secs(c1), "over the limit" if over_limit(n, "cpu10") else secs(c10),
             secs(g), "-" if k is None else dec(k, 2), secs(gs), secs(cached),
             dec(c1 / g, 0) if c1 and g else "", dec(c10 / g, 1) if c10 and g else ""]
    print(("| " + " | ".join(cells) + " |").replace("|  |", "| |"))

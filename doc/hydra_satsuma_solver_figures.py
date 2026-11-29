#!/usr/bin/env python3
"""The results table and the cactus figure of doc/hydra_satsuma_solver.tex.

Scores every arm the way the paper's table does: all 400 official benchmarks
(duplicate hashes count twice), an UNSAT certified when its proof verified in
the main run or in the official-budget re-check runs, PAR-2 = solve time for
SAT and certified UNSAT, 2 x 5000 s otherwise.  Then draws the four-arm
cactus (solve time on x, cumulative solved on y, a dot per benchmark).

    doc/hydra_satsuma_solver_figures.py            # prints the table
    doc/hydra_satsuma_solver_figures.py --cactus   # also rewrites doc/hydra_satsuma_solver_cactus.pdf
    doc/hydra_satsuma_solver_figures.py --scored   # the scored-list table and
                                                   # doc/hydra_satsuma_solver_scored_cactus.pdf

The index named "official" below is the organizers' March 2026 test
selection, not the list the 2026 main track was scored on (see
doc/data/sc2026_selection_erratum_2026-11-27.md).  --scored reads the paired run on the scored list
(doc/competition/*_main_track_2026_scored_5000_*.json), the rerun of
hydra_circuit_satsuma's stages on it (doc/competition/main_2026_scored_stages/,
whose row the paper reports) and the organizers' per-instance results
(sc_results/2026/scores.csv).
"""
import csv, json, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IDX = Path("/Users/greg/projects/sat_benchmarks/main_track_2026_official.jsonl")
SCORED_IDX = Path("/Users/greg/projects/sat_benchmarks/main_track_2026_scored.jsonl")
SCORES = Path("/Users/greg/projects/sat_benchmarks/sc_results/2026/scores.csv")
WINNER = "anders_satsuma-iter-kissat[main]"
# answers of the run's binary (sat 1045f7e) that carry no certificate: the XOR
# stage answered UNSAT when its proof writer declined (fixed in 2e489ca)
NO_CERT = {"lightsout_sat_23_unbounded_totalizer_corner_0_unsat.sanitized",
           "lightsout_sat_24_unbounded_totalizer_corner_0_unsat.sanitized"}
D = ROOT / "doc" / "competition"

def rows(p):
    d = json.load(open(p)); return d["results"] if isinstance(d, dict) else d

def by_hash(p):
    out = {}
    for r in rows(p):
        out.setdefault(r["hash"], r)
    return out

index = [json.loads(l) for l in open(IDX) if l.strip()]
assert len(index) == 400

recheck = {}
for f in ("competition-benchmark_unchecked26_5000_hydra_satsuma.json",
          "competition-benchmark_mchess17_5000_satsuma.json",
          "competition-benchmark_hydra_memout2_5000_hydra_2.json"):
    for h, r in by_hash(D / f).items():
        if r.get("pb_proof_ok") is True:
            recheck[h] = r

# The paper's rows.  hydra is the August 2026 run; the three satsuma-based
# arms are the October reruns under memory-aware scheduling and a 32 GB VM.
# Report names are first come, first served, so the suffixes do not follow
# the dates: satsuma August = no suffix, October = _2; hydra_satsuma August
# = _2, October = no suffix; hydra_circuit_satsuma 09-30 = no suffix,
# October = _2.
ARMS = {
    "hydra": "competition-benchmark_main_track_2026_official_5000_hydra.json",
    "satsuma": "competition-benchmark_main_track_2026_official_5000_satsuma_2.json",
    "hydra_satsuma": "competition-benchmark_main_track_2026_official_5000_hydra_satsuma.json",
    "hydra_circuit_satsuma": "competition-benchmark_main_track_2026_official_5000_hydra_circuit_satsuma_2.json",
}
AUGUST = {
    "satsuma": "competition-benchmark_main_track_2026_official_5000_satsuma.json",
    "hydra_satsuma": "competition-benchmark_main_track_2026_official_5000_hydra_satsuma_2.json",
}
MONTH = {"hydra": "August"}

def score(arm, path, timeout=5000):
    res = by_hash(path)
    sat = unsat = cert = 0; par = 0.0; uncert = []
    for row in index:
        r = res.get(row["hash"])
        if r is None:
            raise SystemExit(f"{arm}: no result for {row['filename']}")
        v = r.get("result")
        if v == "SAT":
            sat += 1; par += r["time_s"]
        elif v == "UNSAT":
            unsat += 1
            ok = r.get("pb_proof_ok") is True or row["hash"] in recheck
            if ok: cert += 1; par += r["time_s"]
            else: par += 2 * timeout; uncert.append(row["filename"].replace(".cnf.xz", ""))
        else:
            par += 2 * timeout
    return dict(solved=sat + unsat, sat=sat, unsat=unsat, certified=cert, par2=par / 400, uncertified=uncert)


def table():
    print(f"{'arm':30s} {'solved':>6s} {'SAT':>4s} {'UNSAT':>5s} {'cert':>5s} {'PAR-2':>8s}  uncertified UNSATs")
    rows = [(arm + (f" ({MONTH[arm]})" if arm in MONTH else " (October)"), f) for arm, f in ARMS.items()]
    rows += [(arm + " (August)", f) for arm, f in AUGUST.items()]
    for label, f in rows:
        s = score(label, D / f)
        print(f"{label:30s} {s['solved']:6d} {s['sat']:4d} {s['unsat']:5d} {s['certified']:5d} {s['par2']:8.2f}  {', '.join(s['uncertified'])}")

def cactus(out):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    def curve(path):
        res = by_hash(D / path)
        ts = sorted(r["time_s"] for row in index for r in [res[row["hash"]]] if r.get("result") in ("SAT", "UNSAT"))
        return ts, list(range(1, len(ts) + 1))
    style = {
        "hydra": dict(color="#3a6fd8", lw=0.9, zorder=3, ms=2.0),
        "satsuma": dict(color="#2fb37a", lw=5.0, alpha=0.45, zorder=1, ms=0),
        "hydra_satsuma": dict(color="#b5651d", lw=0.9, zorder=4, ms=2.0),
        "hydra_circuit_satsuma": dict(color="#8e2bb5", lw=0.9, zorder=5, ms=2.0),
    }
    fig, ax = plt.subplots(figsize=(6.4, 3.9), dpi=150)
    for arm, path in ARMS.items():
        ts, ns = curve(path); st = style[arm]
        ax.plot(ts, ns, "-", color=st["color"], lw=st["lw"], alpha=st.get("alpha", 1.0), zorder=st["zorder"],
                label=f"{arm}{' (' + MONTH[arm] + ')' if arm in MONTH else ''}, {len(ts)} solved")
        if st["ms"]:
            ax.plot(ts, ns, "o", color=st["color"], ms=st["ms"], mew=0, alpha=0.6, zorder=st["zorder"])
    ax.axvline(5000, color="#999", lw=0.8, ls="--", zorder=0)
    ax.text(5000, 40, "5000 s timeout", rotation=90, color="#888", fontsize=7, ha="right", va="bottom")
    ax.set_xlim(0, 5150); ax.set_ylim(0, 400)
    ax.set_xlabel("solve time per instance (s, wall)", fontsize=9)
    ax.set_ylabel("solved instances (cumulative)", fontsize=9)
    ax.tick_params(labelsize=8)
    ax.grid(True, color="#e5e5e5", lw=0.6)
    for s in ("top", "right"): ax.spines[s].set_visible(False)
    leg = ax.legend(loc="lower right", fontsize=8, frameon=False)
    for h in leg.get_lines(): h.set_linewidth(max(h.get_linewidth(), 2.0))
    fig.tight_layout()
    fig.savefig(out)
    print("wrote", out)

def scored():
    """The two arms of the paired run on the scored list, the winner's and the
    virtual best's official results, and the cactus of all four."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    T = 5000
    sidx = [json.loads(l) for l in open(SCORED_IDX) if l.strip()]
    assert len(sidx) == 400 and len({r["hash"] for r in sidx}) == 400
    # satsuma from the paired run; hydra_circuit_satsuma from the stage rerun at and_i_try
    # 4261f7c, which takes satsuma's engine results from the paired run on each hand-off
    here = {"satsuma": by_hash(D / "competition-benchmark_main_track_2026_scored_5000_satsuma.json"),
            "hydra_circuit_satsuma": by_hash(D / "main_2026_scored_stages" /
                                             "competition-benchmark_main_track_2026_scored_5000_hydra_circuit_satsuma.json")}
    paired = by_hash(D / "competition-benchmark_main_track_2026_scored_5000_hydra_circuit_satsuma.json")
    sc = list(csv.DictReader(open(SCORES)))
    assert {r["instanceid"] for r in sc} == {r["hash"] for r in sidx}
    win = {r["instanceid"]: r for r in sc if r["solverid"] == WINNER}
    vbs = {}
    for r in sc:
        if float(r["score"]) < 2 * T and r["status"].endswith("verified"):
            h = r["instanceid"]; vbs[h] = min(vbs.get(h, 1e9), float(r["runtime"]))

    def line(label, times, sat, unsat):
        par = (sum(times) + 2 * T * (400 - len(times))) / 400
        print(f"{label:52s} {len(times):4d} {sat:4d} {unsat:5d} {par:8.1f}")
        return sorted(times)

    print(f"{'arm':52s} {'solved':>4s} {'SAT':>4s} {'UNSAT':>5s} {'PAR-2':>8s}")
    curves = {}
    for arm, res in here.items():
        ok = [res[r["hash"]] for r in sidx if res[r["hash"]]["result"] in ("SAT", "UNSAT")]
        curves[arm] = line(f"{arm} (here, answers)", [x["time_s"] for x in ok],
                           sum(x["result"] == "SAT" for x in ok), sum(x["result"] == "UNSAT" for x in ok))
    ok = [paired[r["hash"]] for r in sidx if paired[r["hash"]]["result"] in ("SAT", "UNSAT")]
    line("hydra_circuit_satsuma (the paired run's binary)", [x["time_s"] for x in ok],
         sum(x["result"] == "SAT" for x in ok), sum(x["result"] == "UNSAT" for x in ok))
    ok = [x for x in ok if x["name"] not in NO_CERT]
    line("  the same, with a certificate", [x["time_s"] for x in ok],
         sum(x["result"] == "SAT" for x in ok), sum(x["result"] == "UNSAT" for x in ok))
    w = [win[r["hash"]] for r in sidx if float(win[r["hash"]]["score"]) < 2 * T]
    curves["winner"] = line("winner in the competition (verified)", [float(x["runtime"]) for x in w],
                            sum(x["status"].startswith("sat") for x in w), sum(x["status"].startswith("unsat") for x in w))
    curves["vbs"] = sorted(vbs.values())
    print(f"{'virtual best of the 33 entrants (verified)':52s} {len(vbs):4d}")

    fig, ax = plt.subplots(figsize=(6.4, 3.9), dpi=150)
    style = [
        ("vbs", "virtual best of the 33 entrants, competition", dict(color="#999999", lw=1.0, ls=":")),
        ("winner", "winner (satsuma-iter+kissat), competition", dict(color="#2fb37a", lw=1.2, ls="--")),
        ("satsuma", "satsuma, here", dict(color="#2fb37a", lw=5.0, alpha=0.45)),
        ("hydra_circuit_satsuma", "hydra_circuit_satsuma, here", dict(color="#8e2bb5", lw=0.9)),
    ]
    for key, label, st in style:
        ts = curves[key]; ns = list(range(1, len(ts) + 1))
        ax.plot(ts, ns, label=f"{label}, {len(ts)}", **st)
        if key == "hydra_circuit_satsuma":
            ax.plot(ts, ns, "o", color=st["color"], ms=2.0, mew=0, alpha=0.6)
    ax.axvline(T, color="#999", lw=0.8, ls="--", zorder=0)
    ax.text(T, 185, "5000 s limit", rotation=90, color="#888", fontsize=7, ha="right", va="bottom")
    ax.set_xlim(0, 5150); ax.set_ylim(0, 400)
    ax.set_xlabel("time per instance (s): here wall clock on the M4 Pro, competition CPU time", fontsize=8)
    ax.set_ylabel("solved instances (cumulative)", fontsize=9)
    ax.tick_params(labelsize=8)
    ax.grid(True, color="#e5e5e5", lw=0.6)
    for s in ("top", "right"): ax.spines[s].set_visible(False)
    leg = ax.legend(loc="lower right", bbox_to_anchor=(0.93, 0.02), fontsize=7.5, frameon=False)
    for h in leg.get_lines(): h.set_linewidth(max(h.get_linewidth(), 2.0))
    fig.tight_layout()
    out = ROOT / "doc" / "hydra_satsuma_solver_scored_cactus.pdf"
    fig.savefig(out)
    print("wrote", out)


if __name__ == "__main__":
    if "--scored" in sys.argv:
        scored()
        sys.exit(0)
    table()
    if "--cactus" in sys.argv:
        # the paper includes the figure from doc/, next to the .tex
        cactus(ROOT / "doc" / "hydra_satsuma_solver_cactus.pdf")

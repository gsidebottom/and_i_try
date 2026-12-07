#!/usr/bin/env python3
"""The tables and the cactus figure of doc/hydra_star_satsuma_solver.tex.

Reads the run of hydra_star_satsuma's stages on the list the 2026 main track
was scored on, its hand-offs scored with satsuma's results of the paired run
of 28 November (doc/competition/main_2026_scored_star_full2/, copied from
sat_benchmarks/runs/ when the run ended); the rerun of hydra_circuit_satsuma's
stages on the same list (doc/competition/main_2026_scored_stages/); the
organizers' per-instance results (sc_results/2026/scores.csv); the
external checks of every stage answer (certs.jsonl of the run); the checks
of its ESIM certificates again on 2 December, one at a time, in version 2
of the format (written by tools/prototypes/esim_threads/recheck.py into the
run's records: esim_recheck_v2_2026-12-02.jsonl that evening, by the Rust
checker of commit 1beaf2f and the Lean checker of commit 706ced9;
esim_recheck_blocks_2026-12-02.jsonl that night, by the Rust checker of
commit 81976a9, which goes from block to block; and
esim_recheck_blocks_and_2026-12-02.jsonl after it, by the Rust checker of
commit 93bb7ef, which also has a loop for AND gates; and
esim_recheck_lists_2026-12-03.jsonl the day after, by the Rust checker of
commit c31ecb8, which also has a list of gates for each bit of the block
number; esim_recheck_rows_2026-12-05.jsonl, by the Rust checker of commit
c808440, which also has rows of 128 words and the test clauses a row at a
time; the file with neither v2, blocks, lists nor rows in its name is the same
re-check on the morning of 2 December, by the checkers of commits f7a7d41
and f9c61a9 on the certificates as kept); and, for what the sweep's
changes of 30 November did, the same run of the day before
(doc/competition/main_2026_scored_star_full/); and the stage runs of 6
December on the two quad_res instances, with the work limit raised
(doc/competition/quad_res_work_limit_2026-12-06/).

    doc/hydra_star_satsuma_solver_figures.py            # prints the tables
    doc/hydra_star_satsuma_solver_figures.py --cactus   # also writes doc/hydra_star_satsuma_solver_cactus.pdf

The time each tactic took on the instances it handed on is read from the
run's logs in sat_benchmarks/runs/main_2026_scored_star_full2/logs when they
are there, and kept in stage_times.json beside the copied results.  The
numbers of section 3.2 on what sim did in the run come from sim's log line
for each instance, kept the same way in sim_lines.json, with the number of
ESIM certificates that are byte for byte those of the run of the day
before.  The word operations of each sweep by the tactic alone, with the
patterns it tests before a model, are in sim_block_order.json beside the
earlier run, written by tools/prototypes/simab/sweeps.py report.
"""
import csv
import json
import re
import statistics as st
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
D = ROOT / "doc" / "competition"
STAR = D / "main_2026_scored_star_full2"
PREV = D / "main_2026_scored_star_full"  # the run of 29 November: every gate at every block
STAGES = D / "main_2026_scored_stages"
RUNS = Path("/Users/greg/projects/sat_benchmarks/runs")
LOGS = RUNS / "main_2026_scored_star_full2" / "logs"
SCORES = Path("/Users/greg/projects/sat_benchmarks/sc_results/2026/scores.csv")
WINNER = "anders_satsuma-iter-kissat[main]"
T = 5000.0


def load(path, backend):
    out = {}
    for line in open(path):
        r = json.loads(line)
        if r["backend"] == backend:
            out[r["hash"]] = r
    return out


def solved(r):
    return r["result"] in ("SAT", "UNSAT")


def score(r):
    return r["time_s"] if solved(r) else 2 * T


def q(xs, p):
    xs = sorted(xs)
    return xs[int(p * (len(xs) - 1))]


sat = load(STAR / "results.jsonl", "satsuma")
star = load(STAR / "results.jsonl", "hydra_star_satsuma")
circ = load(STAGES / "results.jsonl", "hydra_circuit_satsuma")
H = sorted(sat)
assert len(H) == 400 and set(H) == set(star) == set(circ)

# the organizers' verdicts: per instance, the entrants with a verified answer
field = {}
for row in csv.DictReader(open(SCORES)):
    field.setdefault(row["instanceid"], []).append(row)


def verified_by(h):
    return [r["solverid"] for r in field.get(h, []) if r["status"].endswith("-verified")]


def claimed_unverified(h):
    return [r["solverid"] for r in field.get(h, []) if r["status"] in ("sat", "unsat")]


def winner(h):
    rs = [r for r in field.get(h, []) if r["solverid"] == WINNER]
    return rs[0] if rs else None


print("== the arms on the 400 instances")
print(f"{'arm':24} solved  SAT UNSAT timeout  PAR-2  unique vs satsuma")
for name, rows in (("satsuma", sat), ("hydra_circuit_satsuma", circ), ("hydra_star_satsuma", star)):
    sv = [h for h in H if solved(rows[h])]
    uniq = sum(1 for h in sv if not solved(sat[h]))
    print(f"{name:24} {len(sv):6d} {sum(rows[h]['result'] == 'SAT' for h in H):4d} "
          f"{sum(rows[h]['result'] == 'UNSAT' for h in H):5d} {400 - len(sv):7d} "
          f"{sum(score(rows[h]) for h in H) / 400:6.1f} {uniq:6d}")

dec = [h for h in H if solved(star[h]) and not star[h].get("reused_from")]
print(f"\n== stage answers: {len(dec)}")
by = {}
for h in dec:
    k = (star[h].get("prover"), star[h]["result"], star[h].get("proof_format"))
    by.setdefault(k, []).append(star[h]["time_s"])
for k, ts in sorted(by.items(), key=lambda x: (-len(x[1]), str(x[0]))):
    print(f"  {str(k[0]):10} {k[1]:5} {str(k[2]):8} {len(ts):3d}  time {min(ts):.3f} .. {max(ts):.1f} s, "
          f"median {st.median(ts):.2f}")

print("\n== stage answers by family: answers, of them new (satsuma timed out), faster, seconds saved")
fam = {}
for h in dec:
    f = star[h].get("family") or "?"
    e = fam.setdefault(f, dict(n=0, new=0, faster=0, saved=0.0, provers=set(), res=set(), size=0))
    e["n"] += 1
    e["provers"].add(star[h].get("prover"))
    e["res"].add(star[h]["result"])
    if not solved(sat[h]):
        e["new"] += 1
    elif star[h]["time_s"] < sat[h]["time_s"]:
        e["faster"] += 1
        e["saved"] += sat[h]["time_s"] - star[h]["time_s"]
for h in H:
    f = star[h].get("family") or "?"
    if f in fam:
        fam[f]["size"] += 1
for f, e in sorted(fam.items(), key=lambda x: -x[1]["n"]):
    print(f"  {f[:34]:34} {e['n']:3d}/{e['size']:<3d} new {e['new']:3d} faster {e['faster']:3d} "
          f"saved {e['saved']:8.0f} s  {'/'.join(sorted(map(str, e['provers'])))} {'/'.join(sorted(e['res']))}")

new = [h for h in dec if not solved(sat[h])]
print(f"\n== new answers ({len(new)}): instance, family, tactic, answer, time; 2026 entrants verified (unverified claims)")
for h in sorted(new, key=lambda h: (star[h].get("family") or "", star[h]["name"])):
    r = star[h]
    print(f"  {r['name'][:44]:44} {str(r.get('family'))[:26]:26} {str(r.get('prover')):8} {r['result']:5} "
          f"{r['time_s']:8.2f} s  verified by {len(verified_by(h)):2d}, unverified {len(claimed_unverified(h))}")

faster = [h for h in dec if solved(sat[h]) and star[h]["time_s"] < sat[h]["time_s"]]
slower = [h for h in dec if solved(sat[h]) and star[h]["time_s"] >= sat[h]["time_s"]]
print(f"\n== faster: {len(faster)}, {sum(sat[h]['time_s'] - star[h]['time_s'] for h in faster):.0f} s in all; "
      f"slower: {len(slower)}")
for h in sorted(faster, key=lambda h: -(sat[h]["time_s"] - star[h]["time_s"]))[:30]:
    print(f"  {star[h]['name'][:44]:44} {str(star[h].get('prover')):8} {star[h]['time_s']:8.2f} s vs satsuma "
          f"{sat[h]['time_s']:8.1f} s")
for h in slower:
    print(f"  slower: {star[h]['name'][:44]} {star[h]['time_s']:.2f} vs {sat[h]['time_s']:.2f}")

hand = [h for h in H if star[h].get("reused_from")]
pre = [star[h]["prefix_s"] or 0.0 for h in hand]
sv = [h for h in hand if solved(sat[h])]
added = sum(star[h]["time_s"] - sat[h]["time_s"] for h in sv if solved(star[h]))
lost = [star[h]["name"] for h in sv if not solved(star[h])]
print(f"\n== hand-offs: {len(hand)}; stage time {sum(pre):.0f} s in all, median {st.median(pre):.2f}, "
      f"p90 {q(pre, .9):.2f}, p99 {q(pre, .99):.2f}, max {max(pre):.1f} s")
print(f"  of them satsuma solved {len(sv)}: {added:.0f} s added = {added / 400:.2f} PAR-2 points; lost: {len(lost)} {lost}")
common = [h for h in hand if circ[h].get("reused_from")]
pc = [circ[h]["prefix_s"] or 0.0 for h in common]
ps = [star[h]["prefix_s"] or 0.0 for h in common]
dd = [a - b for a, b in zip(ps, pc)]
print(f"  handed on in both runs: {len(common)}; hydra_circuit_satsuma's stages {sum(pc):.0f} s (median {st.median(pc):.2f}), "
      f"hydra_star_satsuma's {sum(ps):.0f} s (median {st.median(ps):.2f}); the difference {sum(dd):.0f} s, "
      f"median {st.median(dd):.2f}, p90 {q(dd, .9):.2f}, max {max(dd):.1f} s")
tfile = STAR / "stage_times.json"
if LOGS.exists():
    per = {}
    for h in hand:
        p = LOGS / f"{h}.hydra_star_satsuma.err"
        if not p.exists():
            continue
        for tac, ms in re.findall(r"c \S+: (\w+(?: stage)?): [^\n]*?([0-9.]+)ms\)", p.read_text(errors="replace")):
            per.setdefault(tac, []).append(float(ms) / 1000)
    tfile.write_text(json.dumps(per) + "\n")
per = json.loads(tfile.read_text()) if tfile.exists() else {}
for tac, xs in sorted(per.items(), key=lambda x: -sum(x[1])):
    print(f"  {tac:16} {len(xs):4d} instances, {sum(xs):6.1f} s in all, median {st.median(xs) * 1000:7.1f} ms, max {max(xs):5.2f} s")
pbig = sorted(hand, key=lambda h: -(star[h]["prefix_s"] or 0))[:4]
print("  the largest: " + ", ".join(f"{star[h]['name'][:36]} {star[h]['prefix_s']:.1f} s" for h in pbig))

# sim on the run (section 3.2): what the tactic did on each instance it
# read, from its log line.  The lines are read from the run's logs when they
# are there, with the variable count of the profile and the gate count of
# each kept ESIM certificate, and kept in sim_lines.json.  The table gates of
# mdp-32-12-unsat's counter are counted from its certificate and the
# benchmark file.
sfile = STAR / "sim_lines.json"
CERTS = LOGS.parent / "certs"
PREV_CERTS = RUNS / "main_2026_scored_star_full" / "certs"


def row_log2(inputs, signals):
    """The words of a row as a power of two, as sim.rs picks it."""
    lw = min(7, max(inputs - 6, 0))
    while lw > 5 and (signals << (lw + 3)) > (4 << 20):
        lw -= 1
    return lw


MDP = Path("/Users/greg/projects/sat_benchmarks/425c81fc3af7f5124b6282583d80df11-mdp-32-12-unsat.cnf.xz")
BWMDM = "a08d0fcc98fe0ce9c53b2fd0c69ccc4b"  # bwmdm_28_2
if LOGS.exists():
    inst = {}
    for h in H:
        p = LOGS / f"{h}.hydra_star_satsuma.err"
        text = p.read_text(errors="replace") if p.exists() else ""
        m = re.search(r"c \S+: sim: ([^\n]*)", text)
        if not m:
            continue
        inst[h] = {"line": m.group(1), "vars": int(re.search(r"profile: (\d+) vars", text).group(1))}
        c = CERTS / f"{h}.hydra_star_satsuma.proof"
        head = c.open().readline().split() if c.exists() else []
        if head[:1] == ["esim"]:
            inst[h]["gates"] = int(head[5])
    tgates = None
    mcert = CERTS / (MDP.name.split("-")[0] + ".hydra_star_satsuma.proof")
    if MDP.exists() and mcert.exists():
        import lzma
        with lzma.open(MDP, "rt") as f:
            cl = [[int(x) for x in ln.split()[:-1]] for ln in f if ln[:1] not in ("c", "p") and ln.strip()]
        tgates = [0, 0]  # `g 3 208` lines, `g t 208` in a version 1 certificate; those citing exactly the four clauses of z = w and (not u or v)
        for ln in open(mcert):
            w = ln.split()
            if w[:1] == ["g"] and w[1:3] in (["3", "208"], ["t", "208"]):
                z, u, v, x = map(int, w[3:7])
                tgates[0] += 1
                tgates[1] += (sorted(sorted(cl[int(i) - 1]) for i in w[7:])
                             == sorted(sorted(c) for c in ([-u, v, -z], [x, -z], [u, -x, z], [-v, -x, z])))
    deps = None  # the gates that depend on each input of bwmdm_28_2, fewest first, from its certificate
    bcert = CERTS / (BWMDM + ".hydra_star_satsuma.proof")
    if bcert.exists():
        sup, count = {}, {}
        for ln in open(bcert):
            w = ln.split()
            if w[:1] == ["i"]:
                for v in map(int, w[1:]):
                    sup[v], count[v] = {v}, 0
            elif w[:1] == ["g"]:
                first = 2 if w[1] == "a" else 3
                args = w[first + 1:first + 1 + {"u": 4, "t": 3, "x": 2, "b": 1, "a": 2}[w[1]]]
                sup[abs(int(w[first]))] = on = set().union(*(sup.get(abs(int(v)), set()) for v in args))
                for v in on:
                    count[v] += 1
        deps = sorted(count.values())
    same = None  # ESIM certificates that the run of 29 November also has, and those byte for byte the same
    if PREV_CERTS.exists():
        same = [0, 0]
        for h, e in inst.items():
            c, pc = CERTS / f"{h}.hydra_star_satsuma.proof", PREV_CERTS / f"{h}.hydra_star_satsuma.proof"
            if "gates" in e and pc.exists():
                same[0] += 1
                same[1] += c.read_bytes() == pc.read_bytes()
    sfile.write_text(json.dumps({"instances": inst, "mdp_32_12_table_gates": tgates, "bwmdm_28_2_dependents": deps,
                                 "certs_same_as_prev": same}, indent=0) + "\n")
if sfile.exists():
    sj = json.loads(sfile.read_text())
    sim = sj["instances"]
    kinds = {"no gates": [], "over the input limit": [], "over the work limit": [], "model": [], "exhausted": []}
    for h, e in sim.items():
        ln = e["line"]
        k = ("no gates" if "(no gates" in ln else "over the input limit" if "over the input limit" in ln else
             "over the work limit" if "for the work limit" in ln else "model" if "model at pattern" in ln else "exhausted")
        assert k != "exhausted" or "no input pattern" in ln, ln
        kinds[k].append(h)
    print(f"\n== sim: read the clauses of {len(sim)} instances: " + ", ".join(f"{k} {len(v)}" for k, v in kinds.items()))
    dsec = [float(re.search(r"([0-9.]+)ms\)", sim[h]["line"]).group(1)) / 1000
            for k in ("no gates", "over the input limit", "over the work limit") for h in kinds[k]]
    dhand = sum(1 for k in ("no gates", "over the input limit", "over the work limit") for h in kinds[k] if h in hand)
    und = sorted(int(re.match(r"does not apply \((\d+) undefined", sim[h]["line"]).group(1)) for h in kinds["over the input limit"])
    print(f"  declines: {len(dsec)}, {sum(dsec):.1f} s in all, median {st.median(dsec):.2f} s, max {max(dsec):.2f} s; "
          f"{dhand} of them hand-offs; over the input limit: {und[0]} to {und[-1]} undefined variables")
    other = [star[h]["name"][:28] for h in kinds["exhausted"] if star[h].get("prover") != "sim"]
    print(f"  exhausted and then answered by another stage: {len(other)} {other}")
    frac = sorted(float(a) / float(b) for a, b in
                  (re.search(r"model at pattern (\S+) of (\S+)", sim[h]["line"]).groups() for h in kinds["model"]))
    print(f"  the {len(frac)} sweeps that ended at a model stopped after {frac[0]:.1%} to {frac[-1]:.1%} of the patterns")
    print("  exhausted sweeps of 5 s or more: instance, inputs, variables, gates, constraints, word operations of the sweep, "
          "with every gate at every block, s, of the sweep per s, words a row")
    rates = []
    swept = {}  # the word operations of each exhausted sweep, and what every gate at every block would be
    for h in sorted(kinds["exhausted"], key=lambda h: star[h]["name"]):
        e = sim[h]
        n, cons, secs = re.search(r"(\d+) inputs: no input pattern satisfies the (\d+) constraints \(([0-9.]+)s", e["line"]).groups()
        n, cons, secs = int(n), int(cons), float(secs)
        m = re.search(r"(\S+) of (\S+) word operations", e["line"])
        if m:
            swept[h] = (float(m.group(1)), float(m.group(2)))
        if secs < 5 or "gates" not in e:
            continue
        ops, full = swept[h]
        assert abs(full / (2 ** (n - 6) * (e["gates"] + cons)) - 1) < 1e-3
        rates.append(ops / secs)
        print(f"    {star[h]['name'][:36]:36} {n:2d} {e['vars']:5d} {e['gates']:5d} {cons:2d} {ops:.3e} {full:.3e} {secs:5.1f} "
              f"{ops / secs:.2e} {1 << row_log2(n, e['vars']):4d}")
    print(f"  {len(rates)} sweeps: {min(rates):.2e} to {max(rates):.2e} word operations per second; "
          f"1e12 word operations take {1e12 / max(rates):.0f} to {1e12 / min(rates):.0f} s")
    ex = [h for h in kinds["exhausted"] if h in swept]
    print(f"  the {len(ex)} exhausted sweeps with a count in their line: {sum(swept[h][0] for h in ex):.3e} word operations, "
          f"{sum(swept[h][1] for h in ex):.3e} with every gate at every block")
    print("  the work limit of 1e12 word operations admits, by inputs: "
          + ", ".join(f"{n}: {int(1e12 // 2 ** (n - 6)):,}" for n in (28, 30, 32, 34, 36, 38, 40))
          + " gates and constraints evaluated at a block on average")
    for h in kinds["over the work limit"]:
        print(f"  over the work limit: {star[h]['name'][:30]} {sim[h]['line']}")
    # the records of the runs up to 30 November have the key with the solver's word of those days
    counted = sj.get("mdp_32_12_table_gates") or sj.get("mdp_32_12_cells")
    if counted:
        a, b = counted
        print(f"  mdp-32-12-unsat: {a} gates with table 208 in its certificate, {b} of them cite exactly the four clauses of z = w and (not u or v)")

# This run against the run of 29 November, whose sweeps evaluated every gate
# at every block of at most 1 MiB (sec:sim): answers, certificates, and
# sim's time on the sweeps both runs made.
pfile = PREV / "sim_lines.json"
if sfile.exists() and pfile.exists():
    psim = json.loads(pfile.read_text())["instances"]
    prev = load(PREV / "results.jsonl", "hydra_star_satsuma")
    secs = lambda ln: float(re.search(r"\(([0-9.]+)s", ln).group(1))
    print("\n== sim: this run against the run of 29 November, made with every gate at every block")
    diff = [h for h in H if star[h]["result"] != prev[h]["result"]]
    print(f"  answers that differ on the 400 instances: {len(diff)} "
          + ", ".join(f"{star[h]['name'][:30]} {prev[h]['result']} then, {star[h]['result']} now" for h in diff))
    tool = [h for h in H if star[h].get("prover") != prev[h].get("prover")]
    print(f"  answers from another stage than then: {len(tool)} "
          + ", ".join(f"{star[h]['name'][:30]} {prev[h].get('prover')} then, {star[h].get('prover')} now" for h in tool))
    same = sj.get("certs_same_as_prev")
    if same:
        print(f"  ESIM certificates that both runs have: {same[0]}; byte for byte the same: {same[1]}")
    for kind, word in (("exhausted", "no input pattern"), ("model", "model at pattern")):
        both = sorted((h for h in kinds[kind] if h in psim and word in psim[h]["line"]), key=lambda h: star[h]["name"])
        a = {h: secs(psim[h]["line"]) for h in both}
        b = {h: secs(sim[h]["line"]) for h in both}
        only = [star[h]["name"][:30] for h in kinds[kind] if h not in both]
        print(f"  {kind} in both runs: {len(both)}; sim's time on them {sum(a.values()):.1f} s then, {sum(b.values()):.1f} s now; "
              f"in this run only: {only}")
        if kind == "exhausted":
            long = [h for h in both if a[h] >= 20]
            r = sorted(a[h] / b[h] for h in long)
            print(f"    the {len(long)} of 20 s or more then: {min(a[h] for h in long):.1f} to {max(a[h] for h in long):.1f} s then, "
                  f"{min(b[h] for h in long):.1f} to {max(b[h] for h in long):.1f} s now; then over now {r[0]:.1f} to {r[-1]:.1f}, "
                  f"median {st.median(r):.1f}; in all {sum(a[h] for h in long):.0f} s then, {sum(b[h] for h in long):.0f} s now")
            print("    by family: sweeps, inputs, s then, s now")
            for f in sorted({star[h].get("family") or "?" for h in both}):
                g = [h for h in both if (star[h].get("family") or "?") == f]
                ins = sorted(int(re.search(r"(\d+) inputs", sim[h]["line"]).group(1)) for h in g)
                print(f"      {f[:36]:36} {len(g):2d}  {ins[0]:2d} to {ins[-1]:2d}  {sum(a[h] for h in g):7.1f}  {sum(b[h] for h in g):7.1f}")
            for h in long:
                print(f"      {star[h]['name'][:40]:40} {a[h]:6.1f} {b[h]:6.1f}  {a[h] / b[h]:5.1f}")
        else:
            frac = lambda ln: (lambda m: float(m.group(1)) / float(m.group(2)))(re.search(r"model at pattern (\S+) of (\S+)", ln))
            fa = sorted(frac(psim[h]["line"]) for h in both)
            fb = sorted(frac(sim[h]["line"]) for h in both)
            sooner = sum(1 for h in both if b[h] < a[h])
            print(f"    they stop after {fb[0]:.1%} to {fb[-1]:.1%} of the patterns, mean {sum(fb) / len(fb):.0%}; then {fa[0]:.1%} to {fa[-1]:.1%}, "
                  f"mean {sum(fa) / len(fa):.0%}; {sooner} of {len(both)} take less time than then; "
                  f"longest {max(b.values()):.1f} s now, {max(a.values()):.1f} s then")
            for h in both:
                print(f"      {star[h]['name'][:40]:40} {a[h]:6.1f} {b[h]:6.1f}  {frac(psim[h]['line']):6.1%} {frac(sim[h]['line']):6.1%}")

# The sweep from block to block (sec:sim): what the order of the inputs is on
# bwmdm_28_2, and the word operations of each sweep by the tactic alone.
bfile = PREV / "sim_block_order.json"
if sfile.exists() and bfile.exists():
    print("\n== sim: from block to block")
    deps = json.loads(sfile.read_text()).get("bwmdm_28_2_dependents")
    bo = json.loads(bfile.read_text())["instances"]
    if deps:
        e = sim[BWMDM]
        lw = row_log2(len(deps), e["vars"])
        outer = deps[:len(deps) - 6 - lw]
        gates = sum(d / 2 ** (c + 1) for c, d in enumerate(outer))
        r = bo[BWMDM]
        blocks = r["patterns"] / 64 / 2 ** lw
        print(f"  bwmdm_28_2: gates that depend on each of its {len(deps)} inputs, fewest first: {deps}")
        print(f"    {6 + lw} block inputs, {len(outer)} outer inputs with {outer[0]} to {outer[-1]}; sum of D(c) / 2^(c+1) = {gates:.1f} of {e['gates']} gates")
        print(f"    the sweep: {r['work']:.4e} of {r['full_work']:.4e} word operations, {100 * r['work'] / r['full_work']:.1f}%; "
              f"a block: {r['work'] / blocks / 2 ** lw:.1f} of {r['full_work'] / blocks / 2 ** lw:.0f} gates and constraints")
    ex = [r for r in bo.values() if r["run"] == "exhausted"]
    print(f"  the {len(ex)} exhausted sweeps by family: instances, inputs, share of the word operations, least to most")
    for f in sorted({r["family"] for r in ex}):
        g = [r for r in ex if r["family"] == f]
        sh = sorted(r["work"] / r["full_work"] for r in g)
        ins = sorted({r["inputs"] for r in g})
        print(f"    {f[:36]:36} {len(g):2d}  {ins[0]:2d} to {ins[-1]:2d}  {100 * sh[0]:5.1f}% to {100 * sh[-1]:5.1f}%")
    tw, tf = sum(r["work"] for r in ex), sum(r["full_work"] for r in ex)
    cmp = {k: sum(1 for r in ex if r.get("certificate") == k) for k in ("the run's", "the old sweep's")}
    print(f"    all {len(ex)}: {tw:.3e} of {tf:.3e} word operations, {100 * tw / tf:.1f}%; certificates byte for byte the same as "
          f"the run's: {cmp['the run' + chr(39) + 's']}, as the old sweep's where another stage answered in the run: {cmp['the old sweep' + chr(39) + 's']}")
    big = [r for r in ex if r["full_work"] >= 3e10]
    print(f"    the {len(big)} of at least 3e10 word operations: {sum(r['work'] for r in big):.3e} of {sum(r['full_work'] for r in big):.3e}, "
          f"{100 * sum(r['work'] for r in big) / sum(r['full_work'] for r in big):.1f}%")
    mo = [r for r in bo.values() if "tested" in r]
    new = sorted(r["tested"] / r["patterns"] for r in mo)
    old = sorted(r["run_tested"] / r["patterns"] for r in mo)
    print(f"  the {len(mo)} sweeps that end at a model stop after {100 * new[0]:.1f}% to {100 * new[-1]:.1f}% of the patterns, mean {100 * sum(new) / len(new):.0f}%; "
          f"in the run {100 * old[0]:.1f}% to {100 * old[-1]:.1f}%, mean {100 * sum(old) / len(old):.0f}%")
    sh = sorted(r["work"] / r["full_work"] for r in mo)
    cost = lambda r, key: r[key] / r["patterns"] * (r["work"] if key == "tested" else r["full_work"])
    print(f"    a block costs {100 * sh[0]:.1f}% to {100 * sh[-1]:.1f}% of its word operations; word operations to the model "
          f"{sum(cost(r, 'tested') for r in mo):.3e}, in the run {sum(cost(r, 'run_tested') for r in mo):.3e}")
    xs = sorted(r["work"] / r["full_work"] for r in mo if r["family"] == "xor-shifting")
    print(f"    the {len(xs)} xor-shifting ones: {100 * xs[0]:.1f}% to {100 * xs[-1]:.1f}%")
    for r in bo.values():
        if r["run"] == "declined":
            print(f"  over the work limit: {r['name'][:30]:30} {r['inputs']} inputs, {r['work']:.3e} of {r['full_work']:.3e} word operations, {100 * r['work'] / r['full_work']:.1f}%")

# the 2026 rules: ESIM and LINP are not accepted.  With --no-sim-unsat sim
# sweeps and then hands on: the sweep's time plus satsuma's.
print("\n== under the 2026 rules: an ESIM or LINP refutation is not accepted, the solver hands on after the tactic")
n2 = 0
par2 = 0.0
moved = []
for h in H:
    r = star[h]
    if solved(r) and not r.get("reused_from") and r.get("proof_format") in ("esim", "linp") and r["result"] == "UNSAT":
        s = sat[h]
        if solved(s) and r["time_s"] + s["time_s"] <= T:
            t = r["time_s"] + s["time_s"]
            n2 += 1
            par2 += t
            moved.append((r["name"], "satsuma", round(t, 1)))
        else:
            par2 += 2 * T
            moved.append((r["name"], "timeout", None))
    else:
        n2 += solved(r)
        par2 += score(r)
print(f"  hydra_star_satsuma: {n2} solved, PAR-2 {par2 / 400:.1f}; {len(moved)} ESIM/LINP refutations handed on: "
      f"{sum(1 for m in moved if m[1] == 'satsuma')} then solved by satsuma, {sum(1 for m in moved if m[1] == 'timeout')} time out")
for m in moved:
    print(f"    {m[0][:44]:44} {m[1]} {m[2] if m[2] is not None else ''}")

# The work limit of 6 December, rho * T with rho = 1.25e9: on this list only
# the two quad_res circuits were over the older limit, so only their rows
# change.  Their stage runs on one thread each, as duo.py starts the stage,
# are in quad_res_work_limit_2026-12-06/results.jsonl.
QR = D / "quad_res_work_limit_2026-12-06" / "results.jsonl"
if QR.exists():
    qr = load(QR, "hydra_star_satsuma")
    print("\n== with the work limit of 6 December: the quad_res instances on one thread")
    for h, r in sorted(qr.items(), key=lambda x: x[1]["name"]):
        print(f"  {r['name']:18} {r['result']} {r.get('proof_format')} in {r['time_s']:.1f} s (CPU {r['cpu_s']:.1f} s); "
              f"in the run {star[h]['result']}, satsuma {sat[h]['result']}, verified by entrants of 2026: {len(verified_by(h))} "
              f"of {len(field.get(h, []))}")
    now = {h: qr.get(h, star[h]) for h in H}
    print(f"  hydra_star_satsuma with them: {sum(solved(now[h]) for h in H)} solved, "
          f"PAR-2 {sum(score(now[h]) for h in H) / 400:.1f}; in the run {sum(solved(star[h]) for h in H)}, "
          f"{sum(score(star[h]) for h in H) / 400:.1f}")

print("\n== against the field of 2026")
vbs = sum(1 for h in H if verified_by(h))
beyond = [h for h in H if solved(star[h]) and not verified_by(h)]
print(f"  virtual best with verified answers: {vbs}; hydra_star_satsuma answers no entrant verified: {len(beyond)}")
for h in beyond:
    print(f"    {star[h]['name'][:44]:44} {star[h]['result']} {str(star[h].get('prover')):8} {str(star[h].get('proof_format')):8} "
          f"unverified claims {claimed_unverified(h)}")
w = [h for h in H if (winner(h) or {}).get("status", "").endswith("-verified")]
print(f"  the winner {WINNER} verified {len(w)}")

cfile = STAR / "certs.jsonl"
if cfile.exists():
    certs = {}
    for line in open(cfile):
        r = json.loads(line)
        certs[(r["hash"], r["backend"])] = r
    print(f"\n== external checks: {len(certs)} of {len(dec)} stage answers checked")
    kinds = {}
    for (h, b), r in certs.items():
        k = "SAT" if r["result"] == "SAT" else r.get("proof_format")
        e = kinds.setdefault(k, dict(n=0, ok=0, checks={}))
        e["n"] += 1
        e["ok"] += r["check"] == "verified"
        for name, c in (r.get("checks") or {}).items():
            e["checks"].setdefault(name, []).append(c["s"])
    for k, e in sorted(kinds.items()):
        print(f"  {k:6} {e['ok']}/{e['n']} verified; " + "; ".join(
            f"{name} median {st.median(ts):.2f} s, max {max(ts):.1f} s, {sum(ts):.0f} s in all"
            for name, ts in e["checks"].items()))
    for r in certs.values():
        if r["check"] != "verified":
            print(f"  NOT VERIFIED: {r['name']} {r['check']}")
    # the ESIM refutations one by one: the header of each kept certificate
    # (esim <version> nv inputs constants gates tests), the solve and both checks
    cdir = CERTS
    print("  ESIM refutations: instance, inputs, gates, certificate, solve, Lean check, Rust check (wall-clock s)")
    es = [r for r in certs.values() if r.get("proof_format") == "esim"]
    for r in sorted(es, key=lambda r: r["name"]):
        head = ""
        cp = cdir / Path(r["cert"]).name if r.get("cert") else None
        if cp is not None and cp.exists():
            with open(cp) as f:
                head = f.readline().split()
        n_in, n_g = (head[3], head[6 - 1]) if len(head) == 7 else ("?", "?")
        ck = r.get("checks") or {}
        print(f"    {r['name'][:40]:40} {n_in:>3} inputs {n_g:>6} gates {r.get('cert_bytes', 0) / 1024:7.0f} KB "
              f"solve {r['time_s']:7.2f}  lean {ck.get('esim_check', {}).get('s', 0):7.1f}  "
              f"verus {ck.get('esim_check_rs', {}).get('s', 0):7.1f}")

    # The ESIM certificates checked again on 2 and 3 December, each check alone on the machine, in
    # five files of passes: the evening's, with the Rust checker that evaluates every gate at every
    # block (commit 1beaf2f) and the Lean checker (commit 706ced9); the night's, with the Rust
    # checker that goes from block to block (commit 81976a9); the one after it, with that
    # checker and a loop for AND gates (commit 93bb7ef); the next day's, with the lists of
    # gates as well (commit c31ecb8); and that of 5 December, with rows of 128 words and the
    # test rows (commit c808440), which is the checker the report's numbers are of.
    # The modes: rust-threads is
    # the Rust checker with a thread for each processor, rust the Rust checker on one thread,
    # rust-threads-keep-order the first with the inputs in the certificate's order, lean the
    # Lean checker.  Wall-clock s, with processor s for the totals.
    passes = [("every gate at every block", STAR / "esim_recheck_v2_2026-12-02.jsonl"),
              ("from block to block, no loop for AND gates", STAR / "esim_recheck_blocks_2026-12-02.jsonl"),
              ("from block to block, no lists of gates", STAR / "esim_recheck_blocks_and_2026-12-02.jsonl"),
              ("from block to block, rows of 64 words", STAR / "esim_recheck_lists_2026-12-03.jsonl"),
              ("from block to block", STAR / "esim_recheck_rows_2026-12-05.jsonl")]
    sets = {}
    for label, rfile in passes:
        if not rfile.exists():
            continue
        recs = [json.loads(line) for line in open(rfile)]
        head = recs[0]
        again = {}
        for r in recs:
            if "mode" in r:
                again.setdefault(r["mode"], {})[r["hash"]] = r
        sets[label] = again
        print(f"\n== ESIM certificates checked again, {label}: {rfile.name}, {head['date']}, one check at a time, "
              f"{head['processors']} processors: "
              + "; ".join(f"{m} {sum(r['verified'] for r in rs.values())}/{len(rs)} verified" for m, rs in again.items()))
        for m, c in head["checkers"].items():
            print(f"  {m:24} {c['command']:40} sha256 {c['sha256'][:16]}")
        for m, rs in again.items():
            ws, cs = [r["wall"] for r in rs.values()], [r["cpu"] for r in rs.values()]
            print(f"  {m:24} wall: median {st.median(ws):.1f} s, max {max(ws):.1f} s, {sum(ws):.0f} s in all; "
                  f"processor: {sum(cs):.0f} s in all; peak memory {min(r['peak_bytes'] for r in rs.values()) / 2**20:.0f} "
                  f"to {max(r['peak_bytes'] for r in rs.values()) / 2**20:.0f} MiB")
    if "every gate at every block" in sets and "from block to block" in sets:
        old, new = sets["every gate at every block"], sets["from block to block"]
        cols = {"lean": old.get("lean"), "rust before": old.get("rust"), "rust-threads before": old.get("rust-threads"),
                "rust": new.get("rust"), "rust-threads": new.get("rust-threads"),
                "rust-threads-keep-order": new.get("rust-threads-keep-order")}
        cols = {m: rs for m, rs in cols.items() if rs is not None and len(rs) == len(es)}
        print("\n== the first and the last file together; `before` is every gate at every block")
        print("  instance, solve, then wall-clock s of: " + ", ".join(cols))
        for r in sorted(es, key=lambda r: r["name"]):
            print(f"    {r['name'][:40]:40} solve {r['time_s']:7.2f}  "
                  + "  ".join(f"{cols[m][r['hash']]['wall']:7.2f}" for m in cols))
        long = [r for r in es if r["time_s"] >= 5]

        def span(xs, digits=2):
            return f"{min(xs):.{digits}f} to {max(xs):.{digits}f} (median {st.median(xs):.{digits}f})"

        def over(a, b, key="wall"):
            return [cols[a][r["hash"]][key] / cols[b][r["hash"]][key] for r in long]

        print(f"  on the {len(long)} refutations whose solve took 5 s or more, a check over its solve: " + "; ".join(
            f"{m} " + span([cols[m][r['hash']]['wall'] / r['time_s'] for r in long]) for m in cols))
        for a, b in (("rust before", "rust"), ("rust-threads before", "rust-threads"),
                     ("rust-threads-keep-order", "rust-threads"), ("rust", "rust-threads"),
                     ("lean", "rust"), ("lean", "rust-threads")):
            if a in cols and b in cols:
                print(f"  on those {len(long)}, {a} over {b}: wall {span(over(a, b))}; processor time {span(over(a, b, 'cpu'))}; "
                      f"all {len(es)} certificates: {sum(x['wall'] for x in cols[a].values()):.0f} s over "
                      f"{sum(x['wall'] for x in cols[b].values()):.0f} s")
        if "rust" in cols:
            run_s = [r["checks"]["esim_check_rs"]["s"] / cols["rust"][r["hash"]]["wall"] for r in long]
            print(f"  on those {len(long)}, the Rust check as timed in the run over rust here: {span(run_s, 1)}")
        # what the loop for AND gates and the lists of gates changed, each between two files of passes:
        # half an hour apart for the loop, a day apart for the lists
        mid = sets.get("from block to block, no loop for AND gates", {})
        prev = sets.get("from block to block, no lists of gates", {})
        lists = sets.get("from block to block, rows of 64 words", {})
        for what, a, b in (("the loop for AND gates", mid, prev), ("the lists of gates", prev, lists),
                           ("rows of 128 words and the test rows", lists, new)):
            for m in ("rust", "rust-threads"):
                if m in a and m in b and len(a[m]) == len(es) and len(b[m]) == len(es):
                    rs = [a[m][r["hash"]]["wall"] / b[m][r["hash"]]["wall"] for r in long]
                    print(f"  on those {len(long)}, {m} without {what} over {m} with: {span(rs)}; all {len(es)} "
                          f"certificates: {sum(x['wall'] for x in a[m].values()):.0f} s over "
                          f"{sum(x['wall'] for x in b[m].values()):.0f} s")

if "--cactus" in sys.argv:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(figsize=(6.4, 3.9), dpi=150)
    for name, rows, color in (("satsuma", sat, "#3a6fd8"), ("hydra_circuit_satsuma", circ, "#b5651d"),
                              ("hydra_star_satsuma", star, "#2fb37a")):
        ts = sorted(max(rows[h]["time_s"], 1e-3) for h in H if solved(rows[h]))
        ax.plot(ts, range(1, len(ts) + 1), "-", lw=1.0, color=color, label=f"{name}, {len(ts)} solved")
        ax.plot(ts, range(1, len(ts) + 1), "o", ms=1.5, mew=0, alpha=0.5, color=color)
    ax.set_xscale("log")
    ax.set_xlim(1e-3, T * 1.2)
    ax.axvline(T, color="#999", lw=0.8, ls="--")
    ax.set_xlabel("time per instance (s, log scale)", fontsize=9)
    ax.set_ylabel("instances solved (cumulative)", fontsize=9)
    ax.tick_params(labelsize=8)
    ax.grid(True, color="#e5e5e5", lw=0.6)
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
    ax.legend(loc="lower right", fontsize=8, frameon=False)
    fig.tight_layout()
    fig.savefig(ROOT / "doc" / "hydra_star_satsuma_solver_cactus.pdf")
    print("\nwrote doc/hydra_star_satsuma_solver_cactus.pdf")

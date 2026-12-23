#!/usr/bin/env python3
"""summary.py OUTDIR [SWEEPDIR...]: the table of a run77.sh run, and of each sweep
directory given (a sweep77.sh run, or JSON files of cones --sweep), to OUTDIR/summary.md and stdout."""
import glob, json, os, sys

out = sys.argv[1]
status = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           '../../../doc/competition/tactix_pilot_2026-12-21/instances.jsonl')):
    d = json.loads(l)
    status[d['hash']] = d
rows = {}
for f in sorted(glob.glob(os.path.join(out, 'json', '*.jsonl'))):
    for l in open(f):
        d = json.loads(l)
        rows.setdefault(d['hash'], {})[d['mode']] = d
failed = open(os.path.join(out, 'failed.txt')).read().split('\n') if os.path.exists(os.path.join(out, 'failed.txt')) else []
failed = [x for x in failed if x]


def hist(d):
    h = d['support_hist']
    return f"{h['le20']}/{h['le40']}/{h['le64']}/{h['le128']}/{h['le256']}/{h['le512']}/{h['over']}"


lines = []
lines.append(f"# Cone supports and linear rank on the 77 open instances\n")
lines.append(f"{len(rows)} of {len(status)} instances measured, {len(failed)} failed or out of time.\n")
lines.append("Reading main is the one the sim tactic in main would use; reading third is from the constants with its own cap, where it differs.\n")
lines.append("Support histogram: constraints with a cone of at most 20 / 40 / 64 / 128 / 256 / 512 inputs / more or unknown.\n")
lines.append("| instance | family | status | vars | gates xor/and/table | reading | inputs | const | constraints | cone min | cone max | ≤40 | joint ≤40 (cons/inputs) | relevant inputs | hist | lin eqs | rank | s |")
lines.append("|---|---|---|---:|---|---|---:|---:|---:|---:|---:|---:|---|---:|---|---:|---:|---:|")
no_gates = []
with_cones = []
rank_pos = []
for h, st in status.items():
    r = rows.get(h)
    if not r:
        lines.append(f"| {st['name']} | {st['family']} | {st['status']} | | | not measured | | | | | | | | | | | | |")
        continue
    m = r.get('main')
    if 'not_applicable' in m:
        no_gates.append((st['name'], m['not_applicable']))
        lines.append(f"| {st['name']} | {st['family']} | {st['status']} | {m['nvars']} | none | {m['not_applicable']} | | | {m['nclauses']} | | | | | | | | | {m['read_s']} |")
        continue
    for mode in ['main', 'third']:
        d = r.get(mode)
        if d is None or (mode == 'third' and (d.get('third_failed') or d['reading'] == m['reading'] and d['inputs'] == m['inputs'])):
            continue
        name = st['name'] if mode == 'main' else '"'
        ineq = f"{d['equations']} ({d['xor_linear']} xor, {d['lit_linear']} unit)" if d['equations'] else "0"
        rank = str(d['rank']) + (' INCONSISTENT' if d['inconsistent'] else '') + (' skipped' if d['rank_skipped'] else '')
        cmax = d['support_max'] if d['support_max'] is not None else '>512'
        lines.append(f"| {name} | {st['family'] if mode == 'main' else ''} | {st['status'] if mode == 'main' else ''} | {d['nvars']} | {d['gates_xor']}/{d['gates_and']}/{d['gates_table']} | {d['reading']} | {d['inputs']} | {d['constants']} | {d['constraints']} | {d['support_min']} | {cmax} | {d['within_limit']} | {d['joint_count']}/{d['joint_inputs']} | {d['relevant_inputs']} | {hist(d)} | {ineq} | {rank} | {d['total_s']} |")
        if mode == 'main':
            if d['within_limit']:
                with_cones.append((st['name'], d['within_limit'], d['constraints'], d['support_min'], d['joint_count'], d['joint_inputs']))
            if d['rank']:
                rank_pos.append((st['name'], d['rank'], d['inputs'], d['inconsistent']))
lines.append("")
lines.append(f"Instances without gates (every variable an input, every clause a constraint): {len(no_gates)}.")
lines.append(f"Instances with gates and a constraint whose cone is within 40 inputs (reading main): {len(with_cones)}.")
for n, w, c, mn, jc, ji in with_cones:
    lines.append(f"- {n}: {w} of {c} constraints, the smallest cone {mn} inputs; {jc} constraints together within {ji} inputs")
lines.append(f"Instances with linear equations of positive rank on the inputs (reading main): {len(rank_pos)}.")
for n, rk, i, inc in rank_pos:
    lines.append(f"- {n}: rank {rk} of {i} inputs{' , INCONSISTENT' if inc else ''}")
if failed:
    lines.append("Failed or out of time:")
    lines += [f"- {x}" for x in failed]
for sw in sys.argv[2:]:
    srows = {}
    for f in sorted(glob.glob(os.path.join(sw, 'json', '*.jsonl')) + glob.glob(os.path.join(sw, '*.jsonl'))):
        for l in open(f):
            d = json.loads(l)
            if 'sweeps' in d:
                srows[d['hash']] = d
    sfailed = open(os.path.join(sw, 'failed.txt')).read().split('\n') if os.path.exists(os.path.join(sw, 'failed.txt')) else []
    sfailed = [x for x in sfailed if x]
    todo = open(os.path.join(sw, 'list.txt')).read().split('\n') if os.path.exists(os.path.join(sw, 'list.txt')) else []
    todo = [x for x in todo if x]
    lines.append("")
    lines.append(f"## Sweeps of the small cones: {os.path.basename(os.path.normpath(sw))}")
    lines.append("")
    reading = sorted({d['reading'] for d in srows.values()})
    lines.append(f"Reading: {', '.join(reading)}. Instances whose status is not SAT with a cone within the limit: {len(todo) or len(srows)} listed, {len(srows)} swept, {len(sfailed)} failed.")
    lines.append("Each row: a cone's inputs, the constraints whose cones are within it, the clauses of the sub-formula, the inputs sim reads it with, the verdict and the seconds. UNSAT refutes the instance.")
    lines.append("")
    refuted = []
    for h, d in srows.items():
        st = status[h]
        parts = []
        for c in d['sweeps']:
            parts.append(f"{c['inputs']} in / {c['constraints']} cons / {c['clauses']} cls / sim {c['sim_inputs']} / {c['verdict']} / {c['s']} s")
            if c['verdict'] == 'UNSAT':
                refuted.append((st['name'], c))
        lines.append(f"- {st['name']} ({st['status']}): " + "; ".join(parts))
    lines.append("")
    lines.append(f"Refuted by a cone sweep: {len(refuted)}." + ("" if not refuted else " " + "; ".join(f"{n} ({c['inputs']} inputs, {c['constraints']} constraints)" for n, c in refuted)))
    if sfailed:
        lines.append("Sweep failures:")
        lines += [f"- {x}" for x in sfailed]
text = '\n'.join(lines) + '\n'
open(os.path.join(out, 'summary.md'), 'w').write(text)
print(text)

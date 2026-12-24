#!/bin/sh
# The hashing measurement of 24 December 2026, as launched: the probe build and the same sources
# after fx_patch.py, every tactic on, up to the point where the engine would start, on the
# instances of `select_instances.py hashing 40`, one run at a time. Both builds take the XORs in
# the order of the first clauses, so the XOR stage does the same work in both.
#
# usage: run_hashing.sh PROBE_SAT FX_SAT WORK_DIR
#
# Results: hashing_2026-12-24.jsonl here; the log in WORK_DIR/hashing.log.
cd "$(dirname "$0")" || exit 1
probe=$1; fx=$2; work=$3
mkdir -p "$work" && python3 select_instances.py hashing 40 > "$work/hashing_hashes.txt" || exit 1
{ date; echo "probe: $probe $(shasum -a 256 "$probe" | cut -c1-16)"; echo "fx: $fx $(shasum -a 256 "$fx" | cut -c1-16)"; } >> "$work/hashing.log"
exec nice -n 19 python3 -u measure.py configs_hashing.json "$work/hashing_hashes.txt" "$work/hashing" hashing_2026-12-24.jsonl probe="$probe" fx="$fx" >> "$work/hashing.log" 2>&1

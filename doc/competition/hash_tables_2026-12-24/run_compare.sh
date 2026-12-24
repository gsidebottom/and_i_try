#!/bin/sh
# The comparison of 24 December 2026, as launched: the build of commit a407f95 (XORs in the hash
# table's order) and the build with the XORs in the order of their first clauses, two runs each,
# on every instance that the XOR stage answers (`select_instances.py order 0`), with the Cook
# prover and the XOR stage on and a proof asked for. veripb checks every proof file that differs
# from one already checked for the instance; every model is checked against every clause.
#
# usage: run_compare.sh OLD_SAT NEW_SAT WORK_DIR
#
# Results: compare_2026-12-24.jsonl here; the log in WORK_DIR/compare.log.
cd "$(dirname "$0")" || exit 1
old=$1; new=$2; work=$3
mkdir -p "$work" && python3 select_instances.py order 0 > "$work/compare_hashes.txt" || exit 1
{ date; echo "old: $old $(shasum -a 256 "$old" | cut -c1-16)"; echo "new: $new $(shasum -a 256 "$new" | cut -c1-16)"; } >> "$work/compare.log"
exec nice -n 19 python3 -u measure.py configs_compare.json "$work/compare_hashes.txt" "$work/compare" compare_2026-12-24.jsonl old="$old" new="$new" >> "$work/compare.log" 2>&1

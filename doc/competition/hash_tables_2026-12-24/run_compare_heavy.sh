#!/bin/sh
# The second comparison of 24 December 2026, as launched: the two builds of run_compare.sh, two
# runs each, on the 40 instances on which the XOR stage took longest and answered nothing
# (`select_instances.py heavy 40`). It measures the work of the elimination, not an answer.
#
# usage: run_compare_heavy.sh OLD_SAT NEW_SAT WORK_DIR
#
# Results: compare_heavy_2026-12-24.jsonl here; the log in WORK_DIR/compare_heavy.log.
cd "$(dirname "$0")" || exit 1
old=$1; new=$2; work=$3
mkdir -p "$work" && python3 select_instances.py heavy 40 > "$work/compare_heavy_hashes.txt" || exit 1
{ date; echo "old: $old $(shasum -a 256 "$old" | cut -c1-16)"; echo "new: $new $(shasum -a 256 "$new" | cut -c1-16)"; } >> "$work/compare_heavy.log"
exec nice -n 19 python3 -u measure.py configs_compare.json "$work/compare_heavy_hashes.txt" "$work/compare_heavy" compare_heavy_2026-12-24.jsonl old="$old" new="$new" >> "$work/compare_heavy.log" 2>&1

#!/bin/sh
# The cost of the fixed orders on the instances with XORs and no answer, as launched on 24
# December 2026: the build before and the build with the fixed orders, one run each, on every
# 17th such instance (`select_instances.py sample 17`).
#
# usage: run_sample.sh OLD_SAT NEW_SAT WORK_DIR
#
# Results: sample_2026-12-24.jsonl here; the log in WORK_DIR/sample.log.
cd "$(dirname "$0")" || exit 1
old=$1; new=$2; work=$3
mkdir -p "$work" && python3 select_instances.py sample 17 > "$work/sample_hashes.txt" || exit 1
{ date; echo "old: $old $(shasum -a 256 "$old" | cut -c1-16)"; echo "new: $new $(shasum -a 256 "$new" | cut -c1-16)"; } >> "$work/sample.log"
exec nice -n 19 python3 -u measure.py configs_sample.json "$work/sample_hashes.txt" "$work/sample" sample_2026-12-24.jsonl old="$old" new="$new" >> "$work/sample.log" 2>&1

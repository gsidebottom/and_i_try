#!/bin/sh
# The two builds of run_compare.sh WITHOUT a proof asked for, as launched on 24 December 2026: the
# build before once and the build with the fixed orders twice, on every instance that the XOR
# stage answers (`select_instances.py order 0`). Without a proof the stage also propagates the
# variables that its elimination forces. Every model is checked against every clause.
#
# usage: run_noproof.sh OLD_SAT NEW_SAT WORK_DIR
#
# Results: noproof_2026-12-24.jsonl here; the log in WORK_DIR/noproof.log.
cd "$(dirname "$0")" || exit 1
old=$1; new=$2; work=$3
mkdir -p "$work" && python3 select_instances.py order 0 > "$work/noproof_hashes.txt" || exit 1
{ date; echo "old: $old $(shasum -a 256 "$old" | cut -c1-16)"; echo "new: $new $(shasum -a 256 "$new" | cut -c1-16)"; } >> "$work/noproof.log"
exec nice -n 19 python3 -u measure.py configs_noproof.json "$work/noproof_hashes.txt" "$work/noproof" noproof_2026-12-24.jsonl old="$old" new="$new" >> "$work/noproof.log" 2>&1

#!/bin/sh
# The A/B run of 23 December 2026, as launched: the Cook prover and the XOR stage of the build
# before the two recognisers (commit c690460, built from `git archive` in the work folder) and
# of the build with them, on every instance of the two lists, one instance at a time, at
# utility priority because another session's run held the performance cores.
#
# usage: run_ab_2026-12-23.sh OLD_SAT NEW_SAT WORK_DIR
#
# Results: ab_2026-12-23.jsonl here; the kept proofs stay in WORK_DIR/proofs for check.py.
cd "$(dirname "$0")" || exit 1
old=$1; new=$2; work=$3
sizes=../../../tools/prototypes/state_sweep/scan_2e16_2026-12-21.jsonl
[ -f "$sizes" ] || sizes=""
{
  date
  echo "old: $old $(shasum -a 256 "$old" | cut -c1-16)"
  echo "new: $new $(shasum -a 256 "$new" | cut -c1-16)"
  echo "sizes: ${sizes:-none}"
} >> "$work/ab.log"
exec taskpolicy -c utility python3 -u ab.py "$old" "$new" ab_2026-12-23.jsonl "$work" "$sizes" 40 >> "$work/ab.log" 2>&1

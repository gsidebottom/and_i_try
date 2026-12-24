#!/bin/sh
# The second order measurement of 24 December 2026, as launched: the second probe build (the
# switch of patch_probe.py with the option mix) with the XORs in the scrambled order, on the
# instances of run_order.sh, one run at a time. report.py joins it to the first measurement.
#
# usage: run_order_mix.sh PROBE2_SAT WORK_DIR
#
# Results: order_mix_2026-12-24.jsonl here; the log in WORK_DIR/order_mix.log.
cd "$(dirname "$0")" || exit 1
probe=$1; work=$2
mkdir -p "$work" && python3 select_instances.py order 40 > "$work/order_mix_hashes.txt" || exit 1
{ date; echo "probe: $probe $(shasum -a 256 "$probe" | cut -c1-16)"; } >> "$work/order_mix.log"
exec nice -n 19 python3 -u measure.py configs_order_mix.json "$work/order_mix_hashes.txt" "$work/order_mix" order_mix_2026-12-24.jsonl probe="$probe" >> "$work/order_mix.log" 2>&1

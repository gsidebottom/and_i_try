#!/bin/sh
# The order measurement of 24 December 2026, as launched: the probe build (the solver of commit
# a407f95 with the switch of patch_probe.py) with the XORs in the hash table's order twice, in the
# order of the first clauses, and in the order of the variables, on the instances of
# `select_instances.py order 40`, one run at a time.
#
# usage: run_order.sh PROBE_SAT WORK_DIR
#
# Results: order_2026-12-24.jsonl here; the log in WORK_DIR/order.log.
cd "$(dirname "$0")" || exit 1
probe=$1; work=$2
mkdir -p "$work" && python3 select_instances.py order 40 > "$work/order_hashes.txt" || exit 1
{ date; echo "probe: $probe $(shasum -a 256 "$probe" | cut -c1-16)"; } >> "$work/order.log"
exec nice -n 19 python3 -u measure.py configs_order.json "$work/order_hashes.txt" "$work/order" order_2026-12-24.jsonl probe="$probe" >> "$work/order.log" 2>&1

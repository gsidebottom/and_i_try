#!/bin/bash
# sweep77.sh MEASURED OUTDIR [PARALLEL] [MAX_INPUTS] [K]
#
# The sweep stage after run77.sh.  For every instance of MEASURED/json
# whose status is not SAT and that has a constraint cone within MAX_INPUTS
# inputs (default 30) under reading main, the K smallest distinct cones
# (default 8) and the joint cone are swept as sub-formulas with
# target-sweep/release/cones, each within 2e10 word operations and 180 s,
# PARALLEL at a time (default 4) at background priority.  A refutation's
# certificate and sub-formula go to OUTDIR/certs.  Resumable.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
LIST=$HERE/../../../doc/competition/tactix_pilot_2026-12-21/instances.jsonl
MEASURED=${1:?MEASURED}
OUT=${2:?OUTDIR}
P=${3:-4}
MAXIN=${4:-30}
K=${5:-8}
mkdir -p "$OUT/json" "$OUT/log" "$OUT/certs"
python3 -I - "$LIST" "$MEASURED/json" "$MAXIN" > "$OUT/list.txt" <<'EOF'
import glob, json, os, sys
lst, measured, maxin = sys.argv[1], sys.argv[2], int(sys.argv[3])
status = {}
for l in open(lst):
    d = json.loads(l)
    status[d['hash']] = d
for f in sorted(glob.glob(os.path.join(measured, '*.jsonl'))):
    for l in open(f):
        d = json.loads(l)
        if d['mode'] != 'main' or 'not_applicable' in d:
            continue
        st = status[d['hash']]
        if st['status'] == 'SAT':
            continue
        h = d['support_hist']
        # the histogram's first two buckets are the cones within 20 and 40 inputs; the exact count within maxin is unknown
        # here, so an instance goes to the sweep when its smallest cone is within maxin
        if d['support_min'] is not None and d['support_min'] <= maxin:
            print(st['hash'], st['name'], st['xz_path'])
EOF
echo "$(wc -l < "$OUT/list.txt") instances to sweep (status not SAT, a cone within $MAXIN inputs)" | tee -a "$OUT/events.log"
export OUT HERE MAXIN K
one() {
    h=$1; n=$2; xz=$3
    out=$OUT/json/$h.jsonl
    [ -s "$out" ] && return 0
    if /usr/bin/time -l gtimeout -k 10 7200 taskpolicy -b "$HERE/target-sweep/release/cones" --xz "$xz" --name "$n" --hash "$h" \
        --modes main --max-inputs "$MAXIN" --sweep "$K" --sweep-work 2e10 --sweep-secs 180 --cert-dir "$OUT/certs" \
        > "$out.tmp" 2> "$OUT/log/$h.log"; then
        mv "$out.tmp" "$out"
    else
        echo "FAILED $h $n exit $?" >> "$OUT/failed.txt"
    fi
}
export -f one
date '+%Y-%m-%d %H:%M:%S start' >> "$OUT/events.log"
xargs -P "$P" -L 1 bash -c 'one "$@"' _ < "$OUT/list.txt"
date '+%Y-%m-%d %H:%M:%S end' >> "$OUT/events.log"
echo DONE > "$OUT/DONE"

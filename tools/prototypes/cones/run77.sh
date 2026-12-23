#!/bin/bash
# run77.sh OUTDIR [PARALLEL]
#
# The 77 open instances of the scored 2026 list through cones, PARALLEL at
# a time (default 4), each at background priority with a limit of TIMEOUT
# seconds (an environment variable, default 1800):
# one JSON file an instance in OUTDIR/json (two lines: the readings main
# and third), its log with the time and memory in OUTDIR/log, the failures
# in OUTDIR/failed.txt, and OUTDIR/DONE at the end.  Resumable: an instance
# with a JSON file is skipped.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
LIST=$HERE/../../../doc/competition/tactix_pilot_2026-12-21/instances.jsonl
OUT=${1:?OUTDIR}
P=${2:-4}
TIMEOUT=${TIMEOUT:-1800}
mkdir -p "$OUT/json" "$OUT/log"
python3 -I -c 'import json, sys
for l in open(sys.argv[1]):
    d = json.loads(l)
    print(d["hash"], d["name"], d["xz_path"])' "$LIST" > "$OUT/list.txt"
export OUT HERE TIMEOUT
one() {
    h=$1; n=$2; xz=$3
    out=$OUT/json/$h.jsonl
    [ -s "$out" ] && return 0
    if /usr/bin/time -l gtimeout -k 10 "$TIMEOUT" taskpolicy -b "$HERE/target/release/cones" --xz "$xz" --name "$n" --hash "$h" \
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

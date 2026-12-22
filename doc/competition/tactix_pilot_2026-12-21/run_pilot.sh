#!/bin/bash
# run_pilot.sh: start (or start again) the pilot of Tactix on the instances that
# hydra_star_satsuma leaves open.  The runner is detached.  It starts no solver before the
# other processes of the machine have used under 150% of one core for five minutes, runs
# ten instances at a time with a limit of 5000 CPU seconds each and a proof file, and marks
# every result that was measured under load.  Instances with a final result are skipped,
# so the same command resumes a stopped run.
#
#   run_pilot.sh           start the runner
#   run_pilot.sh status    print the results so far and the runner's state
#   run_pilot.sh stop      stop the runner and its solvers (SIGTERM to the runner's pid)
set -u
DOC="$(cd "$(dirname "$0")" && pwd)"
RUN=/Users/greg/projects/sat_benchmarks/runs/tactix_pilot_2026-12-21
SOLVER=$RUN/bin/tactix-v0.2.1-f0fed5670
P=$RUN/pass1
mkdir -p "$P"
case "${1:-start}" in
  status)
    python3 "$DOC/pilot.py" status --run-dir "$P"
    tail -2 "$P/load.log" 2>/dev/null
    ;;
  stop)
    if [ -f "$P/runner.pid" ] && kill -0 "$(cat "$P/runner.pid")" 2>/dev/null; then
      kill -TERM "$(cat "$P/runner.pid")" && echo "asked runner $(cat "$P/runner.pid") to stop"
    else
      echo "no runner is alive"
    fi
    ;;
  start)
    if [ -f "$P/runner.pid" ] && kill -0 "$(cat "$P/runner.pid")" 2>/dev/null; then
      echo "runner $(cat "$P/runner.pid") is alive already"; exit 1
    fi
    rm -f "$P/DONE" "$P/GAVE_UP"
    echo "$(date '+%Y-%m-%dT%H:%M:%S') start: $SOLVER sha256 $(shasum -a 256 "$SOLVER" | cut -d' ' -f1)" >> "$P/launches.txt"
    nohup python3 -u "$DOC/pilot.py" run --list "$DOC/instances.jsonl" --run-dir "$P" \
      --solver "$SOLVER" --modelcheck "$RUN/bin/modelcheck" --jobs 10 --cpu-limit 5000 --proof \
      --wait-idle --idle-cpu 150 --busy-cpu 300 --idle-minutes 5 --max-wait-hours 72 \
      --label pass1 >> "$P/runner.log" 2>&1 &
    echo $! > "$P/runner.pid"
    echo "runner started, pid $(cat "$P/runner.pid")"
    ;;
  *) echo "usage: run_pilot.sh [start|status|stop]"; exit 2 ;;
esac

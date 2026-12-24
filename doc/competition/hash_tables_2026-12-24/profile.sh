#!/bin/sh
# Where the solver is, every millisecond, on one formula up to the point where the engine would
# start: `sample` of macOS on the running process, every tactic on, a proof asked for.
#
# usage: profile.sh SAT CNF OUT_PREFIX
#
# Writes OUT_PREFIX.sample.txt (the call stacks), OUT_PREFIX.stderr (the solver's log) and
# OUT_PREFIX.stdout, and OUT_PREFIX.proof where the solver refutes the formula.
# profile_report.py reads the first. A function that the compiler put inside its caller has no
# line of its own there: its time is in the caller's line.
sat=$1; cnf=$2; out=$3
"$sat" -b hydra_star_satsuma --stop-at-fallthrough -t 300 --proof "$out.proof" < "$cnf" > "$out.stdout" 2> "$out.stderr" &
pid=$!
sample "$pid" 900 1 -mayDie -file "$out.sample.txt" > /dev/null 2>&1
wait "$pid"

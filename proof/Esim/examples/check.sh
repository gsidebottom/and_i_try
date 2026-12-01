#!/bin/sh
# The ESIM checker on the examples of this directory: certificates that must
# verify and certificates that must be rejected.  Exits 0 when every verdict
# is the expected one.
#   sh check.sh [path to esim_check]
#
# name.esim was written by the solver's sim tactic, name_built.esim and
# name_forged.esim by make_adder_miter.py or make_mdp.py from the
# construction of the circuit; make_maj_miter.py writes the maj_miter formulas.
cd "$(dirname "$0")" || exit 2
CHECK=${1:-../../.lake/build/bin/esim_check}
fail=0
expect() { # expect VERDICT formula certificate
    got=$("$CHECK" "$2" "$3" 2>&1 | tail -1)
    if [ "$got" = "$1" ]; then echo "ok    $3 on $2: $got"; else echo "FAIL  $3 on $2: got '$got', expected '$1'"; fail=1; fi
}
# a miter of two 4-bit adders: 8 inputs, one block of patterns
expect "s VERIFIED UNSAT" adder4.cnf adder4.esim
expect "s VERIFIED UNSAT" adder4.cnf adder4_built.esim
# 12-bit adders: 24 inputs, 1024 blocks
expect "s VERIFIED UNSAT" adder12.cnf adder12.esim
expect "s VERIFIED UNSAT" adder12.cnf adder12_built.esim
# 8-bit adders with one operand pinned by unit clauses: constants
expect "s VERIFIED UNSAT" adder8_pinned.cnf adder8_pinned.esim
expect "s VERIFIED UNSAT" adder8_pinned.cnf adder8_pinned_built.esim
# parity with noise, as in the competition's mdp family: XORs on four
# variables and the counter's table gates, all of them `g t` lines
expect "s VERIFIED UNSAT" mdp12.cnf mdp12.esim
expect "s VERIFIED UNSAT" mdp12.cnf mdp12_built.esim
# a gate of four inputs, a and majority(b, c, d), in a miter (`g u` line)
expect "s VERIFIED UNSAT" maj_miter.cnf maj_miter.esim
# tampered certificates
expect "s NOT VERIFIED" maj_miter.cnf maj_miter_bad_table.esim
expect "s NOT VERIFIED" mdp12.cnf mdp12_bad_table.esim
expect "s NOT VERIFIED" adder4.cnf adder4_bad_gate.esim
expect "s NOT VERIFIED" adder4.cnf adder4_dropped_input.esim
expect "s NOT VERIFIED" adder4.cnf adder4_no_check.esim
expect "s NOT VERIFIED" adder4.cnf adder4_wrong_check.esim
expect "s NOT VERIFIED" adder4.cnf adder4_unforced_constant.esim
expect "s NOT VERIFIED" adder4.cnf adder4_borrowed_clauses.esim
# a satisfiable formula, the same miter with a bug in one adder: the
# certificate of the good miter, and a well-formed certificate of its own
# circuit, which fails in the sweep
expect "s NOT VERIFIED" adder4_bug.cnf adder4.esim
expect "s NOT VERIFIED" adder4_bug.cnf adder4_bug_forged.esim
# the parity formula allowing two disagreements is satisfiable
expect "s NOT VERIFIED" mdp12_k2.cnf mdp12.esim
expect "s NOT VERIFIED" mdp12_k2.cnf mdp12_k2_forged.esim
expect "s NOT VERIFIED" maj_miter_bug.cnf maj_miter.esim
exit $fail

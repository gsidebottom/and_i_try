#!/bin/sh
# The LINP checker on the examples of this directory: certificates that must
# verify and certificates that must be rejected.  Exits 0 when every verdict
# is the expected one.
#   sh check.sh [path to linp_check]
cd "$(dirname "$0")" || exit 2
CHECK=${1:-../../.lake/build/bin/linp_check}
fail=0
expect() { # expect VERDICT formula certificate
    got=$("$CHECK" "$2" "$3" 2>&1 | tail -1)
    if [ "$got" = "$1" ]; then echo "ok    $3 on $2: $got"; else echo "FAIL  $3 on $2: got '$got', expected '$1'"; fail=1; fi
}
expect "s VERIFIED UNSAT" bool.cnf bool.linp
expect "s VERIFIED UNSAT" gf3.cnf gf3.linp
expect "s VERIFIED UNSAT" gf5.cnf gf5.linp
expect "s NOT VERIFIED" bool.cnf bool_bad_multiplier.linp
expect "s NOT VERIFIED" bool.cnf bool_bad_hint.linp
expect "s NOT VERIFIED" bool.cnf bool_extra_hint.linp
expect "s NOT VERIFIED" bool.cnf bool_zero_pair.linp
expect "s NOT VERIFIED" satlib_tail.cnf satlib_tail_exploit.linp
expect "s NOT VERIFIED" gf3.cnf gf3_bad_multiplier.linp
expect "s NOT VERIFIED" gf3.cnf gf3_missing_hint.linp
expect "s NOT VERIFIED" gf3.cnf gf3_swapped_hints.linp
expect "s NOT VERIFIED" gf3.cnf gf3_bad_rhs.linp
expect "s NOT VERIFIED" gf5.cnf gf3.linp
exit $fail

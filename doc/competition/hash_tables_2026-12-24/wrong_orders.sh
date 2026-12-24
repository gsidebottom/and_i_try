#!/bin/bash
# Other orders of the XORs than the order of their first clauses, and wrong orders of the rows of
# the elimination, against the tests: each version is one change to src/xor_gauss.rs or
# src/parity_pbp.rs, made in a copy of the sources, and a test must fail with it. The first
# version of each list is the order before 24 December 2026, the hash table's own.
#
# One version is known to pass: the rows of the elimination in the order of the XORs, without the
# scramble. The reduced system is the same for every order of the rows, so no test can tell; the
# scramble is there for the work of the elimination, which order_2026-12-24.jsonl measures.
#
# usage: wrong_orders.sh COPY_DIR TARGET_DIR LOG
#
# COPY_DIR is a copy of the repository made with `git archive HEAD | tar -x`; its src, tests,
# Cargo.toml and Cargo.lock are taken again from HEAD, then the working tree's two source files
# and tests/implied_xor_and_graph_pigeonhole.rs are copied in. TARGET_DIR is cargo's target folder
# for the copy. The tests are the unit tests of the two modules and the integration tests, whose
# proofs veripb checks.
repo=$(cd "$(dirname "$0")/../../.." && pwd)
copy=$1; target=$2; log=$3
set -u
[ -f "$copy/Cargo.toml" ] && [ ! -e "$copy/.git" ] || { echo "COPY_DIR must be a copy made with git archive"; exit 1; }
git -C "$repo" archive HEAD src tests Cargo.toml Cargo.lock | tar -x -m -C "$copy" || exit 1
files="xor_gauss.rs parity_pbp.rs"
mkdir -p "$copy/orig"
for f in $files; do cp "$repo/src/$f" "$copy/src/$f" && cp "$repo/src/$f" "$copy/orig/$f" || exit 1; done
cp "$repo/tests/implied_xor_and_graph_pigeonhole.rs" "$copy/tests/" || exit 1
restore() { for f in $files; do cp "$copy/orig/$f" "$copy/src/$f"; done; }
run() { (cd "$copy" && CARGO_TARGET_DIR="$target" nice -n 19 cargo test --release --offline --lib -j 2 -- xor_gauss parity_pbp 2>&1;
         cd "$copy" && CARGO_TARGET_DIR="$target" nice -n 19 cargo test --release --offline -j 2 --test implied_xor_and_graph_pigeonhole 2>&1); }
{ date; echo "sources: $(cd "$repo" && git rev-parse --short HEAD) and the working tree's $files"; echo "unchanged sources:"; } >> "$log"
run | grep -E '^test result|^error' >> "$log"
versions=0; failing=0
wrong() {  # name file old new
  restore
  versions=$((versions + 1))
  python3 - "$copy/src/$2" "$3" "$4" <<'PY'
import sys
path, old, new = sys.argv[1:4]
s = open(path).read()
assert s.count(old) == 1, f"{old!r} occurs {s.count(old)} times"
open(path, "w").write(s.replace(old, new))
PY
  if [ $? -ne 0 ]; then echo "$1: NOT APPLIED" >> "$log"; return; fi
  out=$(run)
  if echo "$out" | grep -q '^test result: FAILED'; then
    failing=$((failing + 1))
    echo "$1: fails $(echo "$out" | grep -c -E '^test .* FAILED$') test(s): $(echo "$out" | grep -E '^test .* FAILED$' | sed 's/^test //; s/ ... FAILED//' | tr '\n' ' ' | sed 's/ $//')" >> "$log"
  elif echo "$out" | grep -q '^error'; then
    echo "$1: DOES NOT COMPILE" >> "$log"
  else
    echo "$1: PASSES" >> "$log"
  fi
}

# The XOR stage's list (xor_gauss::recover_xors).
wrong "stage: the hash table's order" xor_gauss.rs '    xors.sort_by_key(|x| x.0);
' ''
wrong "stage: the order of the variables" xor_gauss.rs 'xors.sort_by_key(|x| x.0);' 'xors.sort_by(|a, b| a.1.vars.cmp(&b.1.vars));'
wrong "stage: the order of the last clauses" xor_gauss.rs 'xors.push((idxs[0], XorConstraint {' 'xors.push((idxs[idxs.len() - 1], XorConstraint {'
wrong "stage: the reverse of the order of the first clauses" xor_gauss.rs 'xors.sort_by_key(|x| x.0);' 'xors.sort_by_key(|x| std::cmp::Reverse(x.0));'
wrong "stage: the two XORs of one group in the other order" xor_gauss.rs 'xors.sort_by_key(|x| x.0);' 'xors.sort_by_key(|x| (x.0, x.1.rhs));'

# The rows of the elimination (xor_gauss::gauss).
wrong "elimination: one XOR is left out of the rows" xor_gauss.rs 'let mut order: Vec<usize> = (0..xors.len()).collect();' 'let mut order: Vec<usize> = (1..xors.len()).collect();'
wrong "elimination: every second XOR is taken twice, the others not at all" xor_gauss.rs 'let mut order: Vec<usize> = (0..xors.len()).collect();' 'let mut order: Vec<usize> = (0..xors.len()).map(|i| i & !1).collect();'
wrong "elimination: the rows in the order of the XORs (the same reduced system: passes)" xor_gauss.rs '    order.sort_unstable_by_key(|&i| scramble(i as u64));
' ''

# The proof writer's list (parity_pbp::recover_xors).
wrong "proof: the hash table's order" parity_pbp.rs '    found.sort_by_key(|x| x.0);
' ''
wrong "proof: the order of the variables" parity_pbp.rs 'found.sort_by_key(|x| x.0);' 'found.sort_by(|a, b| a.1.vars.cmp(&b.1.vars));'
wrong "proof: the order of the last clauses" parity_pbp.rs 'found.push((ids[0], Xor {' 'found.push((ids[ids.len() - 1], Xor {'
wrong "proof: the reverse of the order of the first clauses" parity_pbp.rs 'found.sort_by_key(|x| x.0);' 'found.sort_by_key(|x| std::cmp::Reverse(x.0));'
wrong "proof: the two XORs of one group in the other order" parity_pbp.rs 'found.sort_by_key(|x| x.0);' 'found.sort_by_key(|x| (x.0, x.1.b));'

restore
echo "end: $versions versions, $failing fail a test, $((versions - failing)) do not" >> "$log"

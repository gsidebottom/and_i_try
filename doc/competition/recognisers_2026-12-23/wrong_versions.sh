#!/bin/bash
# Deliberately wrong versions of the two recognisers of 23 December 2026 and of their proof
# writers, against the tests: each version is one change to src/xor_gauss.rs, src/cook_pbp.rs
# or src/parity_pbp.rs, made in a copy of the sources, and the tests must fail with it.
#
# usage: wrong_versions.sh COPY_DIR TARGET_DIR LOG
#
# COPY_DIR gets the tracked files of HEAD if it does not exist, then the working tree's three
# source files and tests/implied_xor_and_graph_pigeonhole.rs. TARGET_DIR is cargo's target
# folder for the copy. The tests are the unit tests of the three modules and the integration
# tests, whose proofs veripb checks. Each version takes one build of both, 4 to 5 minutes at
# utility priority on a loaded machine.
#
# One version is known to pass: "a clause excludes the assignment that satisfies all its
# literals" computes the same XORs, because negating all four variables turns one reading of
# a clause into the other and keeps the parity of the sum.
repo=$(cd "$(dirname "$0")/../../.." && pwd)
copy=$1; target=$2; log=$3
set -u
if [ ! -d "$copy" ]; then
  mkdir -p "$copy" && git -C "$repo" archive HEAD | tar -x -C "$copy" || exit 1
fi
files="xor_gauss.rs cook_pbp.rs parity_pbp.rs"
mkdir -p "$copy/orig" "$copy/tests"
for f in $files; do cp "$repo/src/$f" "$copy/src/$f" && cp "$repo/src/$f" "$copy/orig/$f" || exit 1; done
cp "$repo/tests/implied_xor_and_graph_pigeonhole.rs" "$copy/tests/" || exit 1
restore() { for f in $files; do cp "$copy/orig/$f" "$copy/src/$f"; done; }
run() { (cd "$copy" && CARGO_TARGET_DIR="$target" taskpolicy -c utility cargo test --release --lib -j 2 -- xor_gauss cook_pbp parity_pbp 2>&1;
         cd "$copy" && CARGO_TARGET_DIR="$target" taskpolicy -c utility cargo test --release -j 2 --test implied_xor_and_graph_pigeonhole 2>&1); }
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
    echo "$1: fails $(echo "$out" | grep -c -E '^test .* FAILED$') test(s): $(echo "$out" | grep -E '^test .* FAILED$' | sed 's/^test //; s/ ... FAILED//' | tr '\n' ' ')" >> "$log"
  elif echo "$out" | grep -q '^error'; then
    echo "$1: DOES NOT COMPILE" >> "$log"
  else
    echo "$1: PASSES" >> "$log"
  fi
}

# The XOR rule (xor_gauss::implied_xors4) and its use in the stage.
wrong "xor: part of a parity excluded is enough" xor_gauss.rs 'if excluded & wrong == wrong {' 'if excluded & wrong != 0 {'
wrong "xor: the left-out variable is not inserted" xor_gauss.rs '(p >> q) << (q + 1);' '(p >> q) << q;'
wrong "xor: right-hand sides swapped" xor_gauss.rs '[(false, odd), (true, !odd)]' '[(true, odd), (false, !odd)]'
wrong "xor: a clause excludes the assignment that satisfies all its literals (the same XORs: passes)" xor_gauss.rs 'let p = (ls[0] < 0) as u8 | ((ls[1] < 0) as u8) << 1 | ((ls[2] < 0) as u8) << 2;' 'let p = (ls[0] > 0) as u8 | ((ls[1] > 0) as u8) << 1 | ((ls[2] > 0) as u8) << 2;'
wrong "xor: only three of the four sets of three looked at" xor_gauss.rs '[(x, 3u32), (y, 2), (acd, 1), (bcd, 0)]' '[(x, 3u32), (y, 2), (acd, 1), (acd, 1)]'
wrong "xor: the left-out positions of two sets swapped" xor_gauss.rs '[(x, 3u32), (y, 2), (acd, 1), (bcd, 0)]' '[(x, 3u32), (y, 2), (acd, 0), (bcd, 1)]'
wrong "xor: implied XORs kept over the work cap" xor_gauss.rs '<= mixed_work_cap {
            xors.extend(implied);' '<= u64::MAX {
            xors.extend(implied);'
wrong "xor: a run of any length is tried" xor_gauss.rs 'let end = if j - i <= IMPLIED_RUN_MAX { j } else { i };' 'let end = j;'
wrong "parity proof: the right-hand side of an implied XOR negated" parity_pbp.rs 'b: x.rhs as u8, unit: 0 });' 'b: !x.rhs as u8, unit: 0 });'

# The pigeonhole shape (cook_pbp::detect_graph_pigeonhole) and its proof.
wrong "cook: a hole need not have every clause" cook_pbp.rs 'if pairs[r] != s * (s - 1) / 2 {' 'if false && pairs[r] != s * (s - 1) / 2 {'
wrong "cook: holes of one literal not counted" cook_pbp.rs 'if s == 1 {
            n_holes += 1;
            continue;' 'if s == 1 {
            continue;'
wrong "cook: as many holes as pigeons accepted" cook_pbp.rs 'if n_holes >= pigeon_ids.len() {' 'if n_holes > pigeon_ids.len() {'
wrong "cook: a clause on one variable counts as a pair" cook_pbp.rs 'if la.unsigned_abs() == lb.unsigned_abs() {
            continue;
        }
        let (Some(a), Some(b)) = (numbered(la), numbered(lb)) else {' 'let (Some(a), Some(b)) = (numbered(la), numbered(lb)) else {'
wrong "cook: a pair of literals keyed in the order of its clause" cook_pbp.rs 'mutex_ids.entry((la.min(lb), la.max(lb)))' 'mutex_ids.entry((la, lb))'
wrong "cook: a clause (x v y) excludes x and y" cook_pbp.rs 'let (la, lb) = (-c[0], -c[1]);
        // a clause on one variable excludes nothing between two literals' 'let (la, lb) = (c[0], c[1]);
        // a clause on one variable excludes nothing between two literals'
# No wrong answer, but a lost match: the shared literal counts as one more hole.
wrong "cook: pigeons may share a literal" cook_pbp.rs '|| stamp[v] == mark || number[node(l)] != NONE {' '|| stamp[v] == mark {'
wrong "cook: a clause that repeats literals of the pigeons is one more pigeon" cook_pbp.rs '|| stamp[v] == mark || number[node(l)] != NONE {
                fresh = false;
                break;
            }
            stamp[v] = mark;
        }
        if fresh {
            for &l in c {
                number[node(l)] = lits.len() as u32;' '|| stamp[v] == mark {
                fresh = false;
                break;
            }
            stamp[v] = mark;
        }
        if fresh {
            for &l in c {
                if number[node(l)] != NONE {
                    continue;
                }
                number[node(l)] = lits.len() as u32;'
wrong "cook: division by k in place of k - 1" cook_pbp.rs 'writeln!(w, "{} {} d ;", line, k - 1)?;' 'writeln!(w, "{} {} d ;", line, k)?;'
wrong "cook: a part of one constraint is dropped from the final sum" cook_pbp.rs 'if chunk.len() == 1 {
                next.push(chunk[0]);
                continue;' 'if chunk.len() == 1 {
                continue;'

restore
echo "end: $versions versions, $failing fail a test, $((versions - failing)) do not" >> "$log"

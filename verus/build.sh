#!/bin/sh
# Verify the LINP and ESIM checkers with Verus and build them.
#
#   sh verus/build.sh            verify and build target/linp_check_rs, target/esim_check_rs
#   sh verus/build.sh --verify   verify only
#
# Needs Verus 0.2026.11.22.1ce6a59 (the release this was verified with) and
# the Rust toolchain it pins, 1.100.0 with rustc-dev and llvm-tools.  Set
# VERUS to the verus binary if it is not at the default path below.
#
# --no-cheating makes Verus reject assume, admit, external_body and
# assume_specification anywhere in the verified code.
set -e
cd "$(dirname "$0")"
VERUS=${VERUS:-$HOME/tools/verus/verus-arm64-macos/verus}
mkdir -p target
for c in linp_check esim_check; do
    if [ "$1" = "--verify" ]; then
        "$VERUS" "$c.rs" --no-cheating --triggers-mode silent
    else
        "$VERUS" "$c.rs" --no-cheating --triggers-mode silent --compile -C opt-level=3 -o "target/${c}_rs"
    fi
done

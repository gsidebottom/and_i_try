#!/bin/sh
# Verify the LINP and ESIM checkers with Verus and build them.
#
#   sh verus/build.sh            verify, then build target/release/linp_check_rs, esim_check_rs
#   sh verus/build.sh --verify   verify only
#
# Verification needs Verus 0.2026.11.22.1ce6a59, the release the code is
# verified with, and the Rust toolchain it pins, 1.100.0 with rustc-dev and
# llvm-tools.  Set VERUS to the verus binary if it is not at the default
# path below.  The build is plain cargo: it compiles the same source with
# the proofs erased, as the solver's build does.
#
# --no-cheating makes Verus reject assume, admit, external_body and
# assume_specification anywhere in the verified code.
set -e
cd "$(dirname "$0")"
VERUS=${VERUS:-$HOME/tools/verus/verus-arm64-macos/verus}
"$VERUS" src/lib.rs --crate-type=lib --crate-name certcheck --no-cheating --triggers-mode silent
if [ "$1" != "--verify" ]; then
    cargo build --release --bins
fi

//! `hydra_star_satsuma`: structural tactics in front of satsuma-iter+kissat.
//!
//! Reads a DIMACS CNF on stdin.  Each tactic recognises one kind of structure
//! and decides the formula by a method made for it, SAT with a model or
//! UNSAT with a checkable certificate; where none applies the formula goes
//! to the SAT Competition 2026 winner unchanged.
//!
//! One switch per tactic: `--cook --factoring --xor --circuit --linmod
//! --sim`.  With no tactic named all are on; naming tactics switches on only
//! those; `--no-<tactic>` switches one off; `--all` and `--none` are
//! explicit.  `--proof FILE` names where an UNSAT certificate goes, `-t
//! SECONDS` the time limit; the other options are `sat`'s (`--help`).
//!
//! The pipeline is `sat`'s (`-b hydra_star_satsuma` there is the same
//! solver); the tactics are in `and_i_try::hydra_star`.

#[allow(dead_code)]
#[path = "sat.rs"]
mod sat;

fn main() {
    sat::star_main()
}

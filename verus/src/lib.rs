// Copyright (c) 2026 Greg Sidebottom. Released under Apache 2.0.
//
//! Certificate checkers for unsatisfiable CNF formulas, verified with Verus.
//!
//! - [`linp::check`]: LINP certificates, an inconsistent linear system
//!   modulo `p` read from the clauses.
//! - [`esim::check`]: ESIM certificates, a circuit read from the clauses and
//!   simulated on every input pattern; [`esim::check_threads`] divides the
//!   patterns among threads.
//!
//! Each is verified to satisfy `r ==> unsatisfiable(cnf_view(f@))`, with
//! formulas and unsatisfiability defined in [`cnf`].
//!
//! Verify the crate with Verus (`sh build.sh --verify`).  A cargo build
//! compiles the same source with the proofs erased: the `verus!` macro of
//! `verus_builtin_macros` drops specifications and proofs when Verus is not
//! the compiler.  The `hydra_star_satsuma` solver calls these functions on
//! the certificates it writes; `linp_check_rs` and `esim_check_rs` are the
//! command-line checkers.

pub mod cnf;
pub mod esim;
pub mod linp;

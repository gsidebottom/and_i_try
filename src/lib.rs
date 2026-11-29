//! The library behind the `sat` solver and its hydra backends: CNF and
//! formula handling, the vendored CaDiCaL, the matrix-method backends (dual,
//! boxes), the structural stages (Cook prover, factoring, XOR/GF(2), circuit),
//! the hydra_star tactics, the certificate writers, and the formula
//! simplifier the boxes UI's server (`web_app`) calls.  Copied from the
//! logic repo (github.com/gsidebottom/logic) at commit 83a3e3a; the logic
//! repo's matrix-multiplication and neural modules are not here.
pub mod boxes;
pub mod jqlib;
pub mod cadical;
pub mod cnf;
pub mod controller;
pub mod cook_pbp;
pub mod parity_pbp;
pub mod dual;
pub mod formula;
pub mod matrix;
pub mod nnf_arena;
pub mod preprocess;
pub mod simplify;
pub mod symbreak;
pub mod xor_gauss;
pub mod factoring;
pub mod circuit;
pub mod hydra_star;

pub use preprocess::{preprocess, Preprocessed, ReconstructionStack, PositionMap};
pub use simplify::{simplify, simplify_cnf, simplify_dnf};

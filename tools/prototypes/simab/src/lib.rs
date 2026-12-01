//! The sim tactic of this checkout, and with the feature `old` the one in
//! `src/sim_old.rs`, each compiled from its source file as it is.  With the
//! feature `trial` the tactic is `src/sim_trial.rs` in place of the
//! checkout's: a patched copy, to time a change against it.

#[cfg_attr(not(feature = "trial"), path = "../../../../src/hydra_star/sim.rs")]
#[cfg_attr(feature = "trial", path = "sim_trial.rs")]
pub mod sim_new;

pub mod hydra_star {
    pub use crate::sim_new as sim;

    /// True when every clause has a true literal under `model` (`model[i]` is variable i+1).
    pub fn model_satisfies(model: &[bool], clauses: &[Vec<i32>]) -> bool {
        clauses.iter().all(|c| {
            c.iter().any(|&l| {
                let v = l.unsigned_abs() as usize;
                v >= 1 && v <= model.len() && model[v - 1] == (l > 0)
            })
        })
    }
}

#[cfg(feature = "old")]
#[path = "sim_old.rs"]
pub mod sim_old;

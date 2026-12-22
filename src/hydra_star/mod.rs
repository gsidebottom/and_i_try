//! `hydra_star`: the tactic layer of the `hydra_star_satsuma` solver.
//!
//! A tactic recognises one kind of structure in a CNF and decides the
//! formula by a method made for it: SAT with a model, or UNSAT with a
//! certificate a checker can verify.  Where no tactic applies the formula
//! goes to the general engine unchanged.
//!
//! Detection is shared.  [`Profile::scan`] makes one pass over the clauses;
//! each tactic has a predicate on the profile that must hold for it to
//! apply, and only a tactic the profile admits looks at the clauses again.
//!
//! Tactics, by flag name:
//!
//! | name        | structure                                          | SAT        | UNSAT certificate            |
//! |-------------|----------------------------------------------------|------------|------------------------------|
//! | `cook`      | pigeonhole-type shapes (`cook_pbp`)                | n/a        | VeriPB                       |
//! | `factoring` | a multiplier pinned to a product (`factoring`)     | model      | none (verdict not claimed)   |
//! | `xor`       | parity constraints (`xor_gauss`, `parity_pbp`)     | model      | VeriPB (Gocht-Nordstrom)     |
//! | `circuit`   | hidden multipliers (`circuit`)                     | model      | DRAT prefix + solver proof   |
//! | `linmod`    | linear equations modulo p, one-hot ([`linmod`])    | model      | VeriPB ([`linmod_pbp`]) or LINP ([`linp`]) |
//! | `sim`       | a circuit with few inputs ([`sim`])                | model      | ESIM ([`sim::EsimCert`])     |
//!
//! The first four are the stages of `hydra_circuit_satsuma` and run from
//! `sat`'s pipeline; this module holds the profile, the two new tactics and
//! the switchboard.

pub mod linmod;
pub mod linmod_pbp;
pub mod linp;
pub mod profile;
pub mod sim;

use std::path::Path;
use std::time::Instant;

pub use profile::Profile;

/// Which tactics are switched on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tactics {
    pub cook: bool,
    pub factoring: bool,
    pub xor: bool,
    pub circuit: bool,
    pub linmod: bool,
    pub sim: bool,
}

impl Tactics {
    pub const NAMES: [&'static str; 6] = ["cook", "factoring", "xor", "circuit", "linmod", "sim"];

    pub fn all() -> Tactics {
        Tactics { cook: true, factoring: true, xor: true, circuit: true, linmod: true, sim: true }
    }

    pub fn none() -> Tactics {
        Tactics { cook: false, factoring: false, xor: false, circuit: false, linmod: false, sim: false }
    }

    /// Switch a tactic by name; false when there is no tactic of that name.
    pub fn set(&mut self, name: &str, on: bool) -> bool {
        match name {
            "cook" => self.cook = on,
            "factoring" => self.factoring = on,
            "xor" => self.xor = on,
            "circuit" => self.circuit = on,
            "linmod" => self.linmod = on,
            "sim" => self.sim = on,
            _ => return false,
        }
        true
    }

    pub fn get(&self, name: &str) -> bool {
        match name {
            "cook" => self.cook,
            "factoring" => self.factoring,
            "xor" => self.xor,
            "circuit" => self.circuit,
            "linmod" => self.linmod,
            "sim" => self.sim,
            _ => false,
        }
    }

    /// The enabled tactics, space separated, or "none".
    pub fn list(&self) -> String {
        let on: Vec<&str> = Self::NAMES.iter().copied().filter(|n| self.get(n)).collect();
        if on.is_empty() { "none".to_string() } else { on.join(" ") }
    }
}

/// What the new tactics made of a formula.
pub enum Outcome {
    Sat { tactic: &'static str, model: Vec<bool>, note: String },
    /// `proof_written`: the certificate is in the file the caller named.
    Unsat { tactic: &'static str, proof_format: &'static str, proof_written: bool, note: String },
    /// The sim tactic found no input pattern that passes: unsatisfiable, with
    /// an ESIM certificate.  The caller lets the tactics whose certificates
    /// the competition accepts try first and answers UNSAT with this one
    /// where they decline.
    UnsatHeld { cert: sim::EsimCert, note: String },
    Undecided,
}

pub struct Options<'a> {
    /// Where an UNSAT certificate goes.
    pub proof: Option<&'a Path>,
    /// Write linmod's refutations as VeriPB proofs where
    /// [`linmod_pbp::supported`] allows it, LINP otherwise.  It allows every
    /// refutation of linmod: the moduli are prime and the scopes small.
    /// False: always LINP.
    pub linmod_pbp: bool,
    /// Let the sim tactic answer UNSAT, with an ESIM certificate, when it
    /// has tried every input pattern.  False: it reports and gives no verdict.
    pub sim_unsat: bool,
    pub sim: sim::SimOptions,
}

/// What swept the patterns, for the sim tactic's log line: the GPU or the CPU's threads.
fn swept_by(stats: &sim::SimStats, opt: &Options) -> String {
    if stats.gpu.as_deref().is_some_and(|g| g.starts_with("GPU ")) {
        "on the GPU".into()
    } else {
        format!("{} thread(s)", opt.sim.threads.max(1))
    }
}

/// The sim tactic's GPU note, for its log line, and the reading where it is
/// the one from the constants.
fn gpu_note(stats: &sim::SimStats) -> String {
    let reading = if stats.from_constants { " [gates oriented from the constants]" } else { "" };
    format!("{}{}", stats.gpu.as_ref().map(|g| format!(" [{}]", g)).unwrap_or_default(), reading)
}

/// True when every clause has a true literal under `model` (`model[i]` is variable i+1).
pub fn model_satisfies(model: &[bool], clauses: &[Vec<i32>]) -> bool {
    clauses.iter().all(|c| {
        c.iter().any(|&l| {
            let v = l.unsigned_abs() as usize;
            v >= 1 && v <= model.len() && model[v - 1] == (l > 0)
        })
    })
}

/// Run the tactics of this module that are switched on and that the profile
/// admits, cheapest first.  A SAT outcome has been checked against every
/// clause; an UNSAT outcome has a certificate our own checker accepted.
/// With a proof asked for, linmod answers UNSAT only once its certificate is
/// in the file; where it cannot be written, linmod gives no verdict.
pub fn run_new_tactics(nvars: usize, clauses: &[Vec<i32>], profile: &Profile, tactics: &Tactics,
                       opt: &Options, log: &mut dyn FnMut(&str)) -> Outcome {
    if tactics.linmod {
        if let Some(p) = profile.linmod_possible() {
            let t = Instant::now();
            match linmod::solve(nvars, clauses, p) {
                linmod::Linmod::Sat { model, stats } => {
                    if model_satisfies(&model, clauses) {
                        let note = format!("linmod: {} variables modulo {}, {} equations, rank {}: consistent ({:.1}ms)",
                                           stats.vars, stats.p, stats.equations, stats.rank, t.elapsed().as_secs_f64() * 1e3);
                        return Outcome::Sat { tactic: "linmod", model, note };
                    }
                    log("linmod: internal: the model does not satisfy the formula; no verdict");
                }
                linmod::Linmod::Unsat { cert, stats } => {
                    let mut written = false;
                    let mut format = "linp";
                    if let Some(path) = opt.proof {
                        if opt.linmod_pbp {
                            match linmod_pbp::supported(clauses, &cert) {
                                Ok(()) => format = "pbp",
                                Err(why) => log(&format!("linmod: no VeriPB proof ({}); writing LINP", why)),
                            }
                        }
                        match std::fs::File::create(path) {
                            Ok(f) => {
                                let mut w = std::io::BufWriter::new(f);
                                let ok = if format == "pbp" {
                                    linmod_pbp::emit(nvars, clauses.len(), &cert, &mut w).is_ok()
                                } else {
                                    cert.write(&mut w).is_ok()
                                };
                                written = ok && std::io::Write::flush(&mut w).is_ok();
                            }
                            Err(e) => log(&format!("linmod: cannot create the proof file: {}", e)),
                        }
                    }
                    let note = format!("linmod: {} variables modulo {}, {} equations: inconsistent; the refutation sums {} equations ({:.1}ms)",
                                       stats.vars, stats.p, stats.equations, cert.eqs.len(), t.elapsed().as_secs_f64() * 1e3);
                    match (written, opt.proof) {
                        // a proof was asked for and is not in the file: no verdict, and the
                        // later tactics and the engine run, as after the XOR stage
                        (false, Some(path)) => {
                            let _ = std::fs::remove_file(path);
                            log(&format!("{}, but no proof could be written; no verdict", note));
                        }
                        _ => return Outcome::Unsat { tactic: "linmod", proof_format: format, proof_written: written, note },
                    }
                }
                linmod::Linmod::NotApplicable(why) => {
                    log(&format!("linmod: does not apply ({}, {:.1}ms)", why, t.elapsed().as_secs_f64() * 1e3));
                }
            }
        }
    }
    if tactics.sim && profile.sim_possible(opt.sim.max_inputs) {
        let t = Instant::now();
        match sim::solve(nvars, clauses, &opt.sim) {
            sim::Sim::Sat { model, stats } => {
                if model_satisfies(&model, clauses) {
                    let note = format!("sim: {} XOR, {} AND/OR and {} table gates, {} inputs, {} constants, {} constraints: model at pattern {:.3e} of {:.3e} ({:.1}s, {}){}",
                                       stats.xor_gates, stats.and_gates, stats.table_gates, stats.inputs, stats.constants, stats.constraints, stats.tested,
                                       stats.patterns, stats.seconds, swept_by(&stats, opt), gpu_note(&stats));
                    return Outcome::Sat { tactic: "sim", model, note };
                }
                log("sim: internal: the model does not satisfy the formula; no verdict");
            }
            sim::Sim::Exhausted { stats, cert } => {
                // where going from block to block saved work, how much
                let ops = if stats.work < stats.full_work {
                    format!(", {:.3e} of {:.3e} word operations", stats.work, stats.full_work)
                } else {
                    String::new()
                };
                let what = format!("sim: {} XOR, {} AND/OR and {} table gates, {} inputs: no input pattern satisfies the {} constraints ({:.1}s, {}{}){}",
                                   stats.xor_gates, stats.and_gates, stats.table_gates, stats.inputs, stats.constraints, stats.seconds, swept_by(&stats, opt), ops,
                                   gpu_note(&stats));
                if !opt.sim_unsat {
                    log(&format!("{} -- unsatisfiable; no verdict (--no-sim-unsat)", what));
                } else {
                    match cert.check_static(clauses) {
                        Ok(()) => return Outcome::UnsatHeld { cert, note: what },
                        Err(e) => log(&format!("{} -- internal: the certificate did not check ({}); no verdict", what, e)),
                    }
                }
            }
            sim::Sim::Timeout { stats } => {
                log(&format!("sim: {} inputs: out of time after {:.3e} of {:.3e} patterns ({:.1}s){}", stats.inputs, stats.tested, stats.patterns, stats.seconds,
                             gpu_note(&stats)));
            }
            sim::Sim::NotApplicable(why) => {
                log(&format!("sim: does not apply ({}, {:.1}ms)", why, t.elapsed().as_secs_f64() * 1e3));
            }
        }
    }
    Outcome::Undecided
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn switchboard() {
        let mut t = Tactics::none();
        assert_eq!(t.list(), "none");
        assert!(t.set("linmod", true) && t.set("xor", true));
        assert!(!t.set("no-such-tactic", true));
        assert_eq!(t.list(), "xor linmod");
        assert_eq!(Tactics::all().list(), "cook factoring xor circuit linmod sim");
    }
}

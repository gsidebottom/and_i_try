//! hydra_circuit_satsuma's XOR stage, with a proof asked for, answers UNSAT
//! only with its certificate.  Where the proof writer declines, here because
//! the proof file cannot be created, the formula goes on to the engine; the
//! run stops there (--stop-at-fallthrough), so no engine runs.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

/// a ^ b ^ c = 1 and a ^ b ^ c = 0: elimination refutes it, unit propagation
/// does not.
const CNF: &str = "p cnf 3 8\n1 2 3 0\n1 -2 -3 0\n-1 2 -3 0\n-1 -2 3 0\n\
                   -1 -2 -3 0\n-1 2 3 0\n1 -2 3 0\n1 2 -3 0\n";

/// stdout and stderr of `sat -b hydra_circuit_satsuma` on CNF.
fn sat(proof: Option<&Path>) -> (String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sat"));
    cmd.args(["-b", "hydra_circuit_satsuma", "-t", "60", "--stop-at-fallthrough"]);
    if let Some(p) = proof {
        cmd.arg("--proof").arg(p);
    }
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(CNF.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn xor_unsat_needs_its_certificate_when_a_proof_is_asked_for() {
    let dir = std::env::temp_dir().join(format!("xor_stage_handoff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();

    // The proof can be written: UNSAT with a VeriPB proof.
    let proof = dir.join("p.pbp");
    let (out, err) = sat(Some(&proof));
    assert!(out.contains("s UNSATISFIABLE"), "{err}");
    assert!(err.contains("prover=xor") && err.contains("proof-format=pbp"), "{err}");
    assert!(std::fs::metadata(&proof).map(|m| m.len() > 0).unwrap_or(false));

    // It cannot: no verdict, and the formula goes on to the engine.
    let (out, err) = sat(Some(&dir.join("missing").join("p.pbp")));
    assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{out}\n{err}");
    assert!(err.contains("no proof could be written; no verdict"), "{err}");
    assert!(err.contains("fall-through: stopping before the engine"), "{err}");
    assert!(!err.contains("prover=xor") && !err.contains("proof-format=none"), "{err}");

    // No proof asked for: the stage answers.
    let (out, err) = sat(None);
    assert!(out.contains("s UNSATISFIABLE"), "{err}");
    assert!(err.contains("prover=xor") && err.contains("proof-format=none"), "{err}");

    let _ = std::fs::remove_dir_all(&dir);
}

//! hydra_circuit_satsuma's XOR stage, with a proof asked for, answers UNSAT
//! only with its whole certificate in the file.  Where the proof writer
//! declines, here because the proof file cannot be created or written, the
//! formula goes on to the engine; the run stops there (--stop-at-fallthrough),
//! so no engine runs.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

/// a ^ b ^ c = 1 and a ^ b ^ c = 0: elimination refutes it, unit propagation
/// does not.
const CNF: &str = "p cnf 3 8\n1 2 3 0\n1 -2 -3 0\n-1 2 -3 0\n-1 -2 3 0\n\
                   -1 -2 -3 0\n-1 2 3 0\n1 -2 3 0\n1 2 -3 0\n";

/// Makes every write of `cmd`'s process to a regular file fail, as on a full
/// disk.  The limit on the size of a file is 0, and SIGXFSZ, which would end
/// the process at the first write over the limit, is ignored, so the write
/// fails with EFBIG.  A file can still be created, and pipes still work.
fn without_space(cmd: &mut Command) {
    use std::os::unix::process::CommandExt;
    // SAFETY: between fork and exec the closure makes two system calls and
    // allocates nothing.
    unsafe {
        cmd.pre_exec(|| {
            libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
            let zero = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
            if libc::setrlimit(libc::RLIMIT_FSIZE, &zero) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) }
        });
    }
}

/// stdout and stderr of `sat -b hydra_circuit_satsuma` on CNF.
fn sat(proof: Option<&Path>) -> (String, String) {
    run(proof, false)
}

/// The same with no space for files.
fn sat_without_space(proof: &Path) -> (String, String) {
    run(Some(proof), true)
}

fn run(proof: Option<&Path>, no_space: bool) -> (String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sat"));
    cmd.args(["-b", "hydra_circuit_satsuma", "-t", "60", "--stop-at-fallthrough"]);
    if let Some(p) = proof {
        cmd.arg("--proof").arg(p);
    }
    if no_space {
        without_space(&mut cmd);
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

    // It cannot, because the directory is missing or because there is no
    // space: no verdict, and the formula goes on to the engine.  Without
    // space the file is created and gets no byte; until 5 December the stage
    // then answered UNSAT with proof-format=pbp and an empty file.
    let missing = dir.join("missing").join("p.pbp");
    for (what, cause, (out, err)) in [
        ("missing directory", "cannot create proof", sat(Some(&missing))),
        ("no space", "parity proof emission failed", sat_without_space(&proof)),
    ] {
        assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{what}: {out}\n{err}");
        assert!(err.contains(cause) && err.contains("no proof could be written; no verdict"), "{what}: {err}");
        assert!(err.contains("fall-through: stopping before the engine"), "{what}: {err}");
        assert!(!err.contains("prover=xor") && !err.contains("proof-format="), "{what}: {err}");
    }
    assert!(!proof.exists(), "the stage leaves no part of a proof");

    // No proof asked for: the stage answers.
    let (out, err) = sat(None);
    assert!(out.contains("s UNSATISFIABLE"), "{err}");
    assert!(err.contains("prover=xor") && err.contains("proof-format=none"), "{err}");

    let _ = std::fs::remove_dir_all(&dir);
}

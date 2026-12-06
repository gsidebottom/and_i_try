//! hydra_star_satsuma under the 2026 main-track rules, which accept VeriPB,
//! DPR and GRAT proofs and do not accept LINP or ESIM.
//!
//! - linmod refutes an inconsistent linear system with a VeriPB proof also
//!   when the formula has no at-most-one clause: modulo a prime the proof
//!   does not need them (`and_i_try::hydra_star::linmod_pbp`, step 3).
//!   VeriPB checks the proofs when it is installed.  linmod writes LINP only
//!   on request (`--linmod-proof linp`).
//! - With a proof asked for, the Cook prover, the circuit stage, linmod and
//!   sim answer UNSAT only with the whole certificate in the file.  Where
//!   the file cannot be created (a missing directory) or written (no space),
//!   the formula goes on to the engine.  The XOR stage's test is in
//!   `xor_stage_handoff.rs`.
//! - With `--no-sim-unsat`, a circuit that sim refutes goes on to the
//!   engine.  Every run of the solver here stops there
//!   (`--stop-at-fallthrough`), so no engine runs.
//!
//! The run on 400 random systems is not in the regular run:
//! `cargo test --release --test star_2026_rules -- --ignored --nocapture`.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use and_i_try::hydra_star::{linmod, linmod_pbp, model_satisfies};

/// stdout and stderr of `hydra_star_satsuma ARGS` on `cnf`.
fn star(cnf: &str, args: &[&str]) -> (String, String) {
    run_star(cnf, args, false)
}

/// The same with no space for files: every write to a regular file fails.
fn star_without_space(cnf: &str, args: &[&str]) -> (String, String) {
    run_star(cnf, args, true)
}

fn run_star(cnf: &str, args: &[&str], no_space: bool) -> (String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_hydra_star_satsuma"));
    cmd.args(["-t", "60", "--stop-at-fallthrough"])
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if no_space {
        without_space(&mut cmd);
    }
    let mut child = cmd.spawn().unwrap();
    child.stdin.take().unwrap().write_all(cnf.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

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

/// `veripb` on the PATH or in ~/.cargo/bin, where tools/gbd/check_certs.py
/// looks for it.
fn veripb() -> Option<PathBuf> {
    let path = std::env::var_os("PATH").unwrap_or_default();
    std::env::split_paths(&path)
        .map(|d| d.join("veripb"))
        .chain(std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cargo").join("bin").join("veripb")))
        .find(|p| p.is_file())
}

/// veripb's verdict on `proof` for `cnf`: true for "s VERIFIED UNSATISFIABLE".
fn verified(veripb: &Path, cnf: &Path, proof: &Path) -> (bool, String) {
    let check = Command::new(veripb).arg("--cnf").arg(cnf).arg(proof).output().unwrap();
    let said = format!("{}{}", String::from_utf8_lossy(&check.stdout), String::from_utf8_lossy(&check.stderr));
    (check.status.success() && said.contains("s VERIFIED UNSATISFIABLE"), said)
}

/// A fresh directory for one test's files.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("star_2026_rules-{}-{}", name, std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn dimacs(nvars: usize, cls: &[Vec<i32>]) -> String {
    let mut s = format!("p cnf {} {}\n", nvars, cls.len());
    for c in cls {
        for l in c {
            s.push_str(&format!("{} ", l));
        }
        s.push_str("0\n");
    }
    s
}

/// A system of equations `(variables, coefficients, rhs)` over GF(p) on `n`
/// variables, in the one-hot encoding with the at-least-one clauses only: no
/// at-most-one clause, one all-negative clause per violating tuple.
fn without_at_most_one(p: usize, n: usize, eqs: &[(Vec<usize>, Vec<usize>, usize)]) -> String {
    let var = |x: usize, a: usize| (x * p + a + 1) as i32;
    let mut cls: Vec<Vec<i32>> = (0..n).map(|x| (0..p).map(|a| var(x, a)).collect()).collect();
    for (xs, cs, b) in eqs {
        let k = xs.len();
        for code in 0..p.pow(k as u32) {
            let digits: Vec<usize> = (0..k).map(|i| (code / p.pow((k - 1 - i) as u32)) % p).collect();
            if (0..k).map(|i| cs[i] * digits[i]).sum::<usize>() % p != *b {
                cls.push((0..k).map(|i| -var(xs[i], digits[i])).collect());
            }
        }
    }
    dimacs(n * p, &cls)
}

/// Inconsistent systems: (name, p, number of variables, equations).
fn inconsistent_systems() -> Vec<(String, usize, usize, Vec<(Vec<usize>, Vec<usize>, usize)>)> {
    let mut out = Vec::new();
    // x + y = 0 and y + z = 0 give x = z, and x - z = 1 contradicts
    for p in [3, 5, 7] {
        out.push((format!("triangle-gf{}", p), p, 3, vec![(vec![0, 1], vec![1, 1], 0), (vec![1, 2], vec![1, 1], 0),
                                                          (vec![0, 2], vec![1, p - 1], 1)]));
    }
    // x_i + x_{i+1} = 0 for i < 19 give x_19 = -x_0, and x_0 + x_19 = 1 contradicts: 20 equations
    let mut chain: Vec<(Vec<usize>, Vec<usize>, usize)> = (0..19).map(|i| (vec![i, i + 1], vec![1, 1], 0)).collect();
    chain.push((vec![0, 19], vec![1, 1], 1));
    out.push(("chain-gf3".to_string(), 3, 20, chain));
    // three terms over GF(5): e_i is x_i + 2 x_{i+1} + 3 x_{i+2} = i; e_0 + e_1 is
    // x_0 + 3 x_1 + 3 x_3 = 1, and x_0 + 3 x_1 + 3 x_3 = 2 contradicts
    let mut three: Vec<(Vec<usize>, Vec<usize>, usize)> = (0..4).map(|i| (vec![i, i + 1, i + 2], vec![1, 2, 3], i)).collect();
    three.push((vec![0, 1, 3], vec![1, 3, 3], 2));
    out.push(("three-terms-gf5".to_string(), 5, 6, three));
    out
}

#[test]
fn linmod_refutes_without_at_most_one_clauses_with_a_veripb_proof() {
    let dir = scratch("linmod");
    let checker = veripb();
    if checker.is_none() {
        eprintln!("veripb not found: the VeriPB proofs are written and not checked");
    }
    for (name, p, n, eqs) in inconsistent_systems() {
        let cnf = without_at_most_one(p, n, &eqs);
        let cnf_path = dir.join(format!("{}.cnf", name));
        std::fs::write(&cnf_path, &cnf).unwrap();

        // the default: a VeriPB proof
        let proof = dir.join(format!("{}.pbp", name));
        let (out, err) = star(&cnf, &["--proof", proof.to_str().unwrap()]);
        assert!(out.contains("s UNSATISFIABLE"), "{name}: {out}\n{err}");
        assert!(err.contains("prover=linmod") && err.contains("proof-format=pbp"), "{name}: {err}");
        let text = std::fs::read_to_string(&proof).unwrap();
        assert!(text.starts_with("pseudo-Boolean proof version 3.0\n"), "{name}");
        if let Some(v) = &checker {
            let (ok, said) = verified(v, &cnf_path, &proof);
            assert!(ok, "{name}: veripb: {said}");
        }

        // LINP on request
        let cert = dir.join(format!("{}.linp", name));
        let (out, err) = star(&cnf, &["--linmod-proof", "linp", "--proof", cert.to_str().unwrap()]);
        assert!(out.contains("s UNSATISFIABLE"), "{name}: {out}\n{err}");
        assert!(err.contains("prover=linmod") && err.contains("proof-format=linp"), "{name}: {err}");
        assert!(std::fs::read_to_string(&cert).unwrap().starts_with(&format!("linp 1 {} ", p)), "{name}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// With a proof asked for, linmod answers UNSAT only with its certificate.
/// Where the proof file cannot be created, here because its directory is
/// missing, or written, here because there is no space, linmod gives no
/// verdict and the formula goes on to the engine.  Without a proof asked
/// for, linmod answers.
#[test]
fn linmod_unsat_needs_its_certificate_when_a_proof_is_asked_for() {
    let dir = scratch("linmod-no-proof");
    let (name, p, n, eqs) = &inconsistent_systems()[0];
    let cnf = without_at_most_one(*p, *n, eqs);

    // the proof cannot be written: no verdict, and the run reaches the engine
    let missing = dir.join("missing").join("p.pbp");
    let (out, err) = star(&cnf, &["--linmod", "--proof", missing.to_str().unwrap()]);
    assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{name}: {out}\n{err}");
    assert!(err.contains("cannot create the proof file") && err.contains("no proof could be written; no verdict"), "{err}");
    assert!(err.contains("engine hand-off at") && err.contains("fall-through: stopping before the engine"), "{err}");
    assert!(!err.contains("prover=linmod") && !err.contains("proof-format="), "{err}");

    // no space: the file is created and gets no byte; the same
    let proof = dir.join("p.pbp");
    let (out, err) = star_without_space(&cnf, &["--linmod", "--proof", proof.to_str().unwrap()]);
    assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{name}: {out}\n{err}");
    assert!(err.contains("no proof could be written; no verdict") && err.contains("engine hand-off at"), "{err}");
    assert!(!err.contains("prover=linmod") && !err.contains("proof-format="), "{err}");
    assert!(!proof.exists(), "linmod leaves no part of a proof");

    // no proof asked for: linmod answers
    let (out, err) = star(&cnf, &["--linmod"]);
    assert!(out.contains("s UNSATISFIABLE"), "{name}: {out}\n{err}");
    assert!(err.contains("prover=linmod") && err.contains("proof-format=none"), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// xorshift64*: the random numbers of the random systems.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// A random system over GF(p) on 4 to 10 variables, in the one-hot encoding
/// with the at-least-one clauses only.  A scope of k = 2 to 4 variables
/// (most systems modulo 11: 2 to 3) carries 1 to k - 1 equations, and the
/// clauses forbid every tuple that violates one of them.  In one scope out
/// of four, one variable has coefficient 0 in every equation of the scope;
/// every other coefficient is 0 with probability 1/p.  Scopes are added
/// until there are more equations than variables.  Returns the number of
/// Boolean variables and the clauses.
fn random_system(rng: &mut Rng, p: usize) -> (usize, Vec<Vec<i32>>) {
    let n = 4 + rng.below(7);
    let kmax = if p == 11 && rng.below(4) != 0 { 3 } else { 4 };
    let var = |x: usize, a: usize| (x * p + a + 1) as i32;
    let mut cls: Vec<Vec<i32>> = (0..n).map(|x| (0..p).map(|a| var(x, a)).collect()).collect();
    let mut count = 0;
    while count <= n {
        let k = 2 + rng.below(kmax - 1);
        let mut scope: Vec<usize> = Vec::new();
        while scope.len() < k {
            let x = rng.below(n);
            if !scope.contains(&x) {
                scope.push(x);
            }
        }
        let free = if rng.below(4) == 0 { Some(rng.below(k)) } else { None };
        let neqs = 1 + rng.below(k - 1);
        let eqs: Vec<(Vec<usize>, usize)> = (0..neqs)
            .map(|_| ((0..k).map(|i| if Some(i) == free { 0 } else { rng.below(p) }).collect(), rng.below(p)))
            .collect();
        for code in 0..p.pow(k as u32) {
            let d: Vec<usize> = (0..k).map(|i| (code / p.pow((k - 1 - i) as u32)) % p).collect();
            if eqs.iter().any(|(cs, b)| (0..k).map(|i| cs[i] * d[i]).sum::<usize>() % p != *b) {
                cls.push((0..k).map(|i| -var(scope[i], d[i])).collect());
            }
        }
        count += neqs;
    }
    (n * p, cls)
}

/// What the refutations of a run of random systems contain.  The counts
/// from `terms` to `free_variable` are numbers of refutations, and they
/// count only equations with a coefficient that is not 0: the equations
/// whose case trees have leaves for tuples that satisfy them.
#[derive(Debug, Default)]
struct Coverage {
    /// Inconsistent systems whose proofs were written (and checked).
    refuted: usize,
    /// Of them, modulo 3, 5, 7 and 11.
    moduli: [usize; 4],
    /// With an equation of 2, 3 and 4 terms.
    terms: [usize; 3],
    /// With an equation that has a coefficient 0.
    zero_coefficient: usize,
    /// With two or more equations on one scope.
    shared_scope: usize,
    /// With a variable whose coefficient is 0 in every equation of its scope.
    free_variable: usize,
    /// Refutations that are one equation with every coefficient 0, a scope
    /// with no tuple left: their proofs have no leaf for a tuple that
    /// satisfies an equation.
    no_tuple_left: usize,
    /// Leaves for tuples that satisfy an equation, over all the proofs: the
    /// steps that need the other values of each term to be false.
    satisfying_leaves: usize,
    /// Most equations in one refutation.
    most_equations: usize,
    /// Consistent systems, and systems linmod declined: skipped.
    consistent: usize,
    declined: usize,
    /// Bytes of all the proofs.
    proof_bytes: usize,
}

/// Refute `count` random inconsistent systems without at-most-one clauses,
/// modulo 3, 5, 7 and 11 in turn.  linmod refutes each,
/// [`linmod_pbp::supported`] must allow the proof, and veripb must verify
/// it.  Without veripb the proofs are written and not checked, unless
/// `need_veripb`.  A proof that veripb rejects stays in the scratch
/// directory, and the panic names it.
fn random_refutations(count: usize, seed: u64, need_veripb: bool) -> Coverage {
    let checker = veripb();
    assert!(checker.is_some() || !need_veripb, "veripb not found");
    if checker.is_none() {
        eprintln!("veripb not found: the VeriPB proofs are written and not checked");
    }
    let dir = scratch(&format!("random-{:x}", seed));
    let mut rng = Rng(seed);
    let mut cov = Coverage::default();
    let mut tries = 0;
    while cov.refuted < count {
        assert!(tries < 20 * count, "too few inconsistent systems: {:?}", cov);
        // the next refutation's modulus: 3, 5, 7 and 11 in turn
        let m = cov.refuted % 4;
        let p = [3, 5, 7, 11][m];
        tries += 1;
        let (nvars, cls) = random_system(&mut rng, p);
        let cert = match linmod::solve(nvars, &cls, p) {
            linmod::Linmod::Unsat { cert, .. } => cert,
            linmod::Linmod::Sat { model, .. } => {
                assert!(model_satisfies(&model, &cls), "system {} (seed {:#x}): a model that fails", tries, seed);
                cov.consistent += 1;
                continue;
            }
            linmod::Linmod::NotApplicable(_) => {
                cov.declined += 1;
                continue;
            }
        };
        assert_eq!(linmod_pbp::supported(&cls, &cert), Ok(()), "system {} (seed {:#x}) modulo {}", tries, seed, p);
        let mut proof = Vec::new();
        linmod_pbp::emit(nvars, cls.len(), &cert, &mut proof).unwrap();
        if let Some(v) = &checker {
            let (cnf_path, proof_path) = (dir.join(format!("{}-gf{}.cnf", tries, p)), dir.join(format!("{}-gf{}.pbp", tries, p)));
            std::fs::write(&cnf_path, dimacs(nvars, &cls)).unwrap();
            std::fs::write(&proof_path, &proof).unwrap();
            let (ok, said) = verified(v, &cnf_path, &proof_path);
            assert!(ok, "system {} (seed {:#x}) modulo {}: veripb rejects {}: {}", tries, seed, p, proof_path.display(), said);
            std::fs::remove_file(&cnf_path).unwrap();
            std::fs::remove_file(&proof_path).unwrap();
        }
        // What the refutation contains, over its equations with a coefficient
        // that is not 0; a scope is the sorted list of an equation's field variables.
        let modp = |c: u32| c % cert.p;
        let scope = |e: &and_i_try::hydra_star::linp::Equation| {
            let mut s: Vec<u32> = e.terms.iter().map(|t| t.0).collect();
            s.sort_unstable();
            s
        };
        let eqs: Vec<&and_i_try::hydra_star::linp::Equation> =
            cert.eqs.iter().filter(|e| e.terms.iter().any(|t| modp(t.1) != 0)).collect();
        cov.refuted += 1;
        cov.moduli[m] += 1;
        if eqs.is_empty() {
            cov.no_tuple_left += 1;
        }
        for k in 2..=4 {
            if eqs.iter().any(|e| e.terms.len() == k) {
                cov.terms[k - 2] += 1;
            }
        }
        if eqs.iter().any(|e| e.terms.iter().any(|t| modp(t.1) == 0)) {
            cov.zero_coefficient += 1;
        }
        if eqs.iter().enumerate().any(|(i, e)| eqs[i + 1..].iter().any(|f| scope(f) == scope(e))) {
            cov.shared_scope += 1;
        }
        let free = eqs.iter().any(|e| {
            e.terms.iter().any(|&(x, _)| {
                eqs.iter().filter(|f| scope(f) == scope(e)).all(|f| f.terms.iter().all(|t| t.0 != x || modp(t.1) == 0))
            })
        });
        if free {
            cov.free_variable += 1;
        }
        // an equation with a coefficient that is not 0 is satisfied by p^(k-1) of the p^k tuples
        cov.satisfying_leaves += eqs.iter().map(|e| p.pow(e.terms.len() as u32 - 1)).sum::<usize>();
        cov.most_equations = cov.most_equations.max(cert.eqs.len());
        cov.proof_bytes += proof.len();
    }
    let _ = std::fs::remove_dir_all(&dir);
    cov
}

#[test]
fn linmod_proofs_of_random_systems_without_at_most_one_clauses() {
    let cov = random_refutations(24, 0x2026_1205_0000_0001, false);
    eprintln!("{:?}", cov);
    assert_eq!(cov.moduli, [6, 6, 6, 6]);
}

/// 400 random inconsistent systems without at-most-one clauses, 100 for each
/// modulus; veripb must verify every proof, and the refutations must cover
/// each kind of equation.  This run, on 5 December 2026, was the condition
/// for dropping the at-most-one clauses from the requirements of the VeriPB
/// proof for a prime modulus.  It needs veripb and is not in the regular run.
#[test]
#[ignore]
fn linmod_proofs_of_400_random_systems_without_at_most_one_clauses() {
    let cov = random_refutations(400, 0x2026_1205_0000_0400, true);
    eprintln!("{:?}", cov);
    assert_eq!(cov.moduli, [100, 100, 100, 100]);
    // On 5 December: 297 refutations with satisfying leaves, 192,485 such leaves;
    // terms [193, 213, 182], zero coefficient 296, shared scope 152, free variable 285.
    assert!(cov.refuted - cov.no_tuple_left >= 250, "{:?}", cov);
    assert!(cov.terms.iter().all(|&t| t >= 100), "{:?}", cov);
    assert!(cov.zero_coefficient >= 100 && cov.shared_scope >= 100 && cov.free_variable >= 100, "{:?}", cov);
}

#[test]
fn no_sim_unsat_hands_a_refuted_circuit_to_the_engine() {
    let dir = scratch("sim");
    let miter = Path::new(env!("CARGO_MANIFEST_DIR")).join("doc/hydra_star_satsuma_solver_examples/miter.cnf");
    let cnf = std::fs::read_to_string(&miter).unwrap();
    let proof = dir.join("miter.esim");

    // the default: sim's refutation, held while the later tactics try, then the answer
    let (out, err) = star(&cnf, &["--proof", proof.to_str().unwrap()]);
    assert!(out.contains("s UNSATISFIABLE"), "{out}\n{err}");
    assert!(err.contains("prover=sim") && err.contains("proof-format=esim"), "{err}");
    assert!(!err.contains("engine hand-off"), "{err}");

    // --no-sim-unsat: no verdict from sim, and the formula reaches the engine
    let (out, err) = star(&cnf, &["--no-sim-unsat", "--proof", proof.to_str().unwrap()]);
    assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{out}\n{err}");
    assert!(err.contains("no verdict (--no-sim-unsat)"), "{err}");
    assert!(err.contains("engine hand-off at") && err.contains("fall-through: stopping before the engine"), "{err}");
    assert!(!err.contains("prover=sim") && !err.contains("proof-format=esim"), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// With a proof asked for, sim answers UNSAT only with its ESIM certificate.
/// Where the proof file cannot be created, here because its directory is
/// missing, or written, here because there is no space, sim gives no verdict
/// at the hand-off and the formula goes on to the engine.  Without a proof
/// asked for, sim answers.
#[test]
fn sim_unsat_needs_its_certificate_when_a_proof_is_asked_for() {
    let dir = scratch("sim-no-proof");
    let miter = Path::new(env!("CARGO_MANIFEST_DIR")).join("doc/hydra_star_satsuma_solver_examples/miter.cnf");
    let cnf = std::fs::read_to_string(&miter).unwrap();

    // the proof cannot be written: no verdict, and the run reaches the engine
    let missing = dir.join("missing").join("miter.esim");
    let (out, err) = star(&cnf, &["--sim", "--proof", missing.to_str().unwrap()]);
    assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{out}\n{err}");
    assert!(err.contains("cannot create proof") && err.contains("sim: unsatisfiable, but no proof could be written; no verdict"), "{err}");
    assert!(err.contains("engine hand-off at") && err.contains("fall-through: stopping before the engine"), "{err}");
    assert!(!err.contains("prover=sim") && !err.contains("proof-format="), "{err}");
    assert!(!missing.exists());

    // no space: the file is created and gets no byte; the same
    let proof = dir.join("miter.esim");
    let (out, err) = star_without_space(&cnf, &["--sim", "--proof", proof.to_str().unwrap()]);
    assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{out}\n{err}");
    assert!(err.contains("sim: unsatisfiable, but no proof could be written; no verdict") && err.contains("engine hand-off at"), "{err}");
    assert!(!err.contains("prover=sim") && !err.contains("proof-format="), "{err}");
    assert!(!proof.exists(), "sim leaves no part of a proof");

    // no proof asked for: sim answers
    let (out, err) = star(&cnf, &["--sim"]);
    assert!(out.contains("s UNSATISFIABLE"), "{out}\n{err}");
    assert!(err.contains("prover=sim") && err.contains("proof-format=none"), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The pigeonhole formula of n pigeons and n - 1 holes: each pigeon in a
/// hole, and no hole with two pigeons.  The Cook prover refutes it.
fn pigeonhole(n: usize) -> String {
    let m = n - 1;
    let v = |i: usize, j: usize| (i * m + j + 1) as i32;
    let mut cls: Vec<Vec<i32>> = (0..n).map(|i| (0..m).map(|j| v(i, j)).collect()).collect();
    for j in 0..m {
        for i in 0..n {
            for k in i + 1..n {
                cls.push(vec![-v(i, j), -v(k, j)]);
            }
        }
    }
    dimacs(n * m, &cls)
}

/// With a proof asked for, the Cook prover answers UNSAT only with the whole
/// proof in the file.  Where the file cannot be created (a missing directory)
/// or written (no space), the prover gives no verdict and the formula goes on
/// to the engine.  Until 5 December the run then ended with exit code 2 and
/// no answer, or, with no space, answered UNSAT with an empty proof file.
/// Without a proof asked for, the prover answers.
#[test]
fn cook_unsat_needs_its_whole_proof_when_one_is_asked_for() {
    let dir = scratch("cook");
    let cnf = pigeonhole(4);
    let proof = dir.join("php.pbp");

    // the proof is written: UNSAT, and VeriPB accepts the proof where it is installed
    let (out, err) = star(&cnf, &["--cook", "--proof", proof.to_str().unwrap()]);
    assert!(out.contains("s UNSATISFIABLE"), "{out}\n{err}");
    assert!(err.contains("prover=cook") && err.contains("proof-format=pbp"), "{err}");
    if let Some(veripb) = veripb() {
        let cnf_path = dir.join("php.cnf");
        std::fs::write(&cnf_path, &cnf).unwrap();
        let (ok, said) = verified(&veripb, &cnf_path, &proof);
        assert!(ok, "{said}");
    }

    // a missing directory, and no space: no verdict, and the run reaches the engine
    let missing = dir.join("missing").join("php.pbp");
    for (what, cause, (out, err)) in [
        ("missing directory", "cannot create proof", star(&cnf, &["--cook", "--proof", missing.to_str().unwrap()])),
        ("no space", "cook-pbp emission failed", star_without_space(&cnf, &["--cook", "--proof", proof.to_str().unwrap()])),
    ] {
        assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{what}: {out}\n{err}");
        assert!(err.contains(cause), "{what}: {err}");
        assert!(err.contains("cook: unsatisfiable, but no proof could be written; no verdict"), "{what}: {err}");
        assert!(err.contains("engine hand-off at") && err.contains("fall-through: stopping before the engine"), "{what}: {err}");
        assert!(!err.contains("prover=cook") && !err.contains("proof-format="), "{what}: {err}");
    }
    assert!(!proof.exists() && !missing.exists(), "the prover leaves no part of a proof");

    // no proof asked for: the prover answers
    let (out, err) = star(&cnf, &["--cook"]);
    assert!(out.contains("s UNSATISFIABLE") && err.contains("prover=cook"), "{out}\n{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Seed 42 of `tools/selftest_cnf2aig.py`: multiplexers on four inputs,
/// nested in pairs, against the same functions on the products of inputs;
/// a miter of three outputs, unsatisfiable.  The circuit stage applies with
/// its thresholds lowered (`CIRCUIT`), and its probe refutes the formula.
/// With one conflict for the probe, the passes and CaDiCaL refute it.
const MUX_MITER: &str = "p cnf 15 47\n\
    2 -1 4 0\n2 1 -4 0\n-2 -3 4 0\n-2 3 -4 0\n-1 3 5 0\n-1 4 5 0\n3 4 5 0\n1 -3 -5 0\n1 -4 -5 0\n\
    -3 -4 -5 0\n-6 2 0\n-6 3 0\n-6 1 0\n6 -2 -3 -1 0\n2 -1 7 0\n2 1 -7 0\n-2 -3 7 0\n-2 3 -7 0\n\
    8 3 0\n8 7 0\n-8 -3 -7 0\n-9 -3 0\n-9 -7 0\n9 3 7 0\n-1 -8 10 0\n-1 8 -10 0\n1 -9 10 0\n\
    1 9 -10 0\n-11 3 0\n-11 1 0\n11 -3 -1 0\n-12 2 0\n-12 11 0\n12 -2 -11 0\n-13 5 10 0\n\
    -13 -5 -10 0\n13 -5 10 0\n13 5 -10 0\n-14 4 7 0\n-14 -4 -7 0\n14 -4 7 0\n14 4 -7 0\n\
    -15 6 12 0\n-15 -6 -12 0\n15 -6 12 0\n15 6 -12 0\n13 14 15 0\n";

/// The circuit stage alone, with the thresholds of `tools/circuit/stage_test.py`.
const CIRCUIT: [&str; 7] = ["--circuit", "--circuit-min-products", "1", "--circuit-min-share", "1", "--circuit-min-sharing", "1"];

/// With a proof asked for, the circuit stage answers UNSAT only once the
/// whole certificate is in the file: the passes' prefix and CaDiCaL's proof,
/// which the stage writes in a work directory and then copies there.
/// Where the copy fails (a missing directory) or a write fails (no space;
/// here CaDiCaL's own proof file is cut short first), the stage gives no
/// verdict and the formula goes on to the engine.  Until 5 December it
/// answered UNSAT in both cases, with a warning, and with no space it left
/// an empty proof file.  Both ways to the answer are tested: the probe and
/// the passes.  Without a proof asked for, the stage answers.
#[test]
fn circuit_unsat_needs_its_whole_certificate_when_one_is_asked_for() {
    let dir = scratch("circuit");
    let proof = dir.join("miter.drat");
    let missing = dir.join("missing").join("miter.drat");
    for (way, probe) in [("probe", "20000"), ("factor, cuts + cadical", "1")] {
        let args = |path: Option<&Path>| -> Vec<String> {
            let mut a: Vec<String> = CIRCUIT.iter().map(|s| s.to_string()).collect();
            a.extend(["--circuit-probe-conflicts".to_string(), probe.to_string()]);
            if let Some(p) = path {
                a.extend(["--proof".to_string(), p.to_str().unwrap().to_string()]);
            }
            a
        };
        let run = |path: Option<&Path>, no_space: bool| {
            let a = args(path);
            let a: Vec<&str> = a.iter().map(|s| s.as_str()).collect();
            if no_space { star_without_space(MUX_MITER, &a) } else { star(MUX_MITER, &a) }
        };

        // the certificate is written: UNSAT, by the way under test
        let (out, err) = run(Some(&proof), false);
        assert!(out.contains("s UNSATISFIABLE"), "{way}: {out}\n{err}");
        assert!(err.contains(&format!("circuit stage decided ({way}) UNSAT")), "{way}: {err}");
        assert!(err.contains("prover=circuit-cadical") && err.contains("proof-format=drat"), "{way}: {err}");
        assert!(std::fs::metadata(&proof).map(|m| m.len() > 0).unwrap_or(false), "{way}: the certificate is in the file");

        // a missing directory, and no space: no verdict, and the run reaches the engine
        for (what, cause, (out, err)) in [
            ("missing directory", "No such file or directory", run(Some(&missing), false)),
            ("no space", "the solver's proof is not all in its file", run(Some(&proof), true)),
        ] {
            assert!(out.contains("s UNKNOWN") && !out.contains("s UNSATISFIABLE"), "{way}, {what}: {out}\n{err}");
            assert!(err.contains("the certificate cannot be written to") && err.contains(cause), "{way}, {what}: {err}");
            assert!(err.contains(&format!("circuit stage: unsatisfiable ({way}), but no proof could be written; no verdict")), "{way}, {what}: {err}");
            assert!(err.contains("engine hand-off at") && err.contains("fall-through: stopping before the engine"), "{way}, {what}: {err}");
            assert!(!err.contains("prover=") && !err.contains("proof-format="), "{way}, {what}: {err}");
        }
        assert!(!proof.exists() && !missing.exists(), "{way}: the stage leaves no part of a certificate");

        // no proof asked for: the stage answers
        let (out, err) = run(None, false);
        assert!(out.contains("s UNSATISFIABLE") && err.contains("prover=circuit-cadical"), "{way}: {out}\n{err}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

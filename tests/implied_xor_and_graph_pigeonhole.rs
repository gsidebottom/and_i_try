//! Two recognisers of 23 December 2026, from the solver's command line to
//! VeriPB's verdict on the proof.
//!
//! - The XOR stage recovers an XOR on four variables that clauses on three
//!   of them imply (`and_i_try::xor_gauss::implied_xors4`).  "Exactly two of
//!   four" in its direct encoding is such a set of clauses, and the
//!   even-colouring formulas are made of it: one variable an edge of a
//!   graph, and at each vertex exactly half of the edges true.  The stage
//!   refutes them by elimination, and the proof is Gocht and Nordström's.
//! - The Cook prover recognises a pigeonhole on a bipartite graph, in which
//!   a pigeon has an edge to some of the holes only
//!   (`and_i_try::cook_pbp::detect_graph_pigeonhole`), and refutes it by
//!   counting where it has fewer holes than pigeons.
//! - Since 24 December 2026 the XOR stage takes its XORs in the order of the
//!   first clause of each, so one formula gives one proof file.
//!
//! Every run of the solver here stops where the formula would go to the
//! engine (`--stop-at-fallthrough`), so no engine runs.  VeriPB checks the
//! proofs when it is installed.
//!
//! The runs on random formulas are not in the regular run:
//! `cargo test --release --test implied_xor_and_graph_pigeonhole -- --ignored --nocapture`.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// stdout and stderr of `hydra_star_satsuma ARGS` on `cnf`.
fn star(cnf: &str, args: &[&str]) -> (String, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_hydra_star_satsuma"))
        .args(["-t", "60", "--stop-at-fallthrough"])
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(cnf.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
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
    let dir = std::env::temp_dir().join(format!("implied_xor_and_graph_pigeonhole-{}-{}", name, std::process::id()));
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

/// What the solver said about a formula.
#[derive(Debug, PartialEq)]
enum Answer {
    Unsat,
    Sat(Vec<bool>),
    Unknown,
}

/// The solver's answer on `cls` with a proof asked for, its stderr, and the
/// proof file.  An UNSAT answer has `prover` and a VeriPB proof in the file,
/// which `checker` must verify; a SAT answer has a model that satisfies
/// every clause.  A proof that veripb rejects stays in `dir`.
fn answer(dir: &Path, name: &str, nvars: usize, cls: &[Vec<i32>], tactic: &str, prover: &str, checker: Option<&Path>) -> (Answer, String) {
    let cnf = dimacs(nvars, cls);
    let cnf_path = dir.join(format!("{}.cnf", name));
    let proof = dir.join(format!("{}.pbp", name));
    std::fs::write(&cnf_path, &cnf).unwrap();
    let _ = std::fs::remove_file(&proof);
    let (out, err) = star(&cnf, &[tactic, "--proof", proof.to_str().unwrap()]);
    let ans = if out.contains("s UNSATISFIABLE") {
        assert!(err.contains(&format!("prover={}", prover)) && err.contains("proof-format=pbp"), "{name}: {err}");
        let text = std::fs::read_to_string(&proof).unwrap();
        assert!(text.starts_with("pseudo-Boolean proof version 3.0\n") && text.ends_with("end pseudo-Boolean proof;\n"), "{name}");
        if let Some(v) = checker {
            let (ok, said) = verified(v, &cnf_path, &proof);
            assert!(ok, "{name}: veripb rejects {}: {said}", proof.display());
        }
        Answer::Unsat
    } else if out.contains("s SATISFIABLE") {
        let mut model = vec![false; nvars];
        for line in out.lines().filter(|l| l.starts_with("v ")) {
            for l in line[2..].split_whitespace().map(|t| t.parse::<i32>().unwrap()).filter(|&l| l != 0) {
                model[l.unsigned_abs() as usize - 1] = l > 0;
            }
        }
        assert!(cls.iter().all(|c| c.iter().any(|&l| model[l.unsigned_abs() as usize - 1] == (l > 0))), "{name}: the model fails a clause");
        Answer::Sat(model)
    } else {
        assert!(out.contains("s UNKNOWN") && err.contains("fall-through: stopping before the engine"), "{name}: {out}\n{err}");
        Answer::Unknown
    };
    if ans != Answer::Unsat {
        assert!(!proof.exists(), "{name}: a proof file without an UNSAT answer");
    }
    let _ = std::fs::remove_file(&cnf_path);
    let _ = std::fs::remove_file(&proof);
    (ans, err)
}

/// True when some assignment of the `nvars` variables satisfies `cls`.
fn satisfiable(nvars: usize, cls: &[Vec<i32>]) -> bool {
    assert!(nvars <= 24);
    (0..1u64 << nvars).any(|a| cls.iter().all(|c| c.iter().any(|&l| (a >> (l.unsigned_abs() - 1) & 1 == 1) == (l > 0))))
}

/// xorshift64*: the random numbers of the random formulas.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        ((self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 33) % n as u64) as usize
    }
}

// ─── Even colouring: XORs that "exactly two of four" implies ────────────────

/// "Exactly two of the four literals" in its direct encoding: every three
/// of them have a true one and a false one.
fn two_of_four(ls: [i32; 4]) -> Vec<Vec<i32>> {
    let mut cls = Vec::new();
    for out in 0..4 {
        let three: Vec<i32> = (0..4).filter(|&i| i != out).map(|i| ls[i]).collect();
        cls.push(three.clone());
        cls.push(three.iter().map(|l| -l).collect());
    }
    cls
}

/// The even-colouring formula of the graph on `n` vertices in a circle,
/// each joined to the two before it and the two after it: 2n edges, one
/// variable an edge, exactly two true edges at each vertex.  Each edge of
/// `split` is two edges in a row, joined at a new vertex with exactly one
/// true edge.  Every variable lies at two vertices, so the sum of all the
/// equations is 0 = (the number of split edges) modulo 2.  The literal of
/// variable v is negated where `flip` has bit v - 1.  Returns the number of
/// variables and the clauses.
fn even_colouring(n: usize, split: &[usize], flip: u64) -> (usize, Vec<Vec<i32>>) {
    assert!(n >= 5);
    let lit = |v: usize| if flip >> (v - 1) & 1 == 1 { -(v as i32) } else { v as i32 };
    // edge 2i joins i and i + 1, edge 2i + 1 joins i and i + 2; variable e + 1
    let ends = |e: usize| (e / 2, (e / 2 + 1 + e % 2) % n);
    let mut nvars = 2 * n;
    // the variable of edge e at its second vertex, where the edge is split
    let mut second: Vec<usize> = (1..=2 * n).collect();
    let mut cls = Vec::new();
    for &e in split {
        nvars += 1;
        second[e] = nvars;
        cls.extend([vec![lit(e + 1), lit(nvars)], vec![-lit(e + 1), -lit(nvars)]]);
    }
    for v in 0..n {
        let at: Vec<i32> = (0..2 * n)
            .filter(|&e| ends(e).0 == v || ends(e).1 == v)
            .map(|e| lit(if ends(e).1 == v { second[e] } else { e + 1 }))
            .collect();
        cls.extend(two_of_four([at[0], at[1], at[2], at[3]]));
    }
    (nvars, cls)
}

#[test]
fn the_xor_stage_refutes_even_colouring_with_a_veripb_proof() {
    let dir = scratch("even-colouring");
    let checker = veripb();
    if checker.is_none() {
        eprintln!("veripb not found: the VeriPB proofs are written and not checked");
    }
    for (n, flip) in [(5, 0), (6, 0), (7, 0b1011_0110_0101), (9, 0x2_5a5a)] {
        // one split edge: an odd sum, unsatisfiable
        let (nv, cls) = even_colouring(n, &[3], flip);
        let name = format!("ec{}-{:x}", n, flip);
        let (ans, err) = answer(&dir, &name, nv, &cls, "--xor", "xor", checker.as_deref());
        assert_eq!(ans, Answer::Unsat, "{name}: {err}");
        assert!(err.contains("XOR system inconsistent"), "{name}: {err}");
        // n XORs on four variables and one on two are all the equations
        assert!(err.contains(&format!("({} XORs in refutation", n + 1)), "{name}: {err}");

        // no split edge: satisfiable (every second edge of the circle, say), and never refuted
        let (nv, cls) = even_colouring(n, &[], flip);
        let (ans, err) = answer(&dir, &format!("{name}-sat"), nv, &cls, "--xor", "xor", checker.as_deref());
        assert_ne!(ans, Answer::Unsat, "{name}: {err}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Without a proof asked for the stage answers too.  Of the other tactics
/// only sim answers, because a formula this small is a circuit of 7 inputs
/// to it: with the XOR stage and sim switched off nothing answers.
#[test]
fn even_colouring_is_the_xor_stages_among_the_proof_writing_tactics() {
    let (nv, cls) = even_colouring(6, &[0], 0);
    let cnf = dimacs(nv, &cls);
    let (out, err) = star(&cnf, &["--xor"]);
    assert!(out.contains("s UNSATISFIABLE") && err.contains("prover=xor") && err.contains("proof-format=none"), "{out}\n{err}");
    let (out, err) = star(&cnf, &["--cook", "--factoring", "--circuit", "--linmod"]);
    assert!(out.contains("s UNKNOWN") && !err.contains("prover="), "{out}\n{err}");
}

/// One formula gives one proof file.  The stage takes its XORs in the order
/// of the first clause of each; until 24 December 2026 it took them in the
/// order of a hash table, which changes from run to run.
#[test]
fn the_xor_stage_writes_one_proof_file_for_one_formula() {
    let dir = scratch("one-proof");
    let checker = veripb();
    // The cycle x1 ^ x2 = 1, x2 ^ x3 = 0, ..., x60 ^ x1 = 0, an odd sum: 60
    // XORs written out, edge (7 i) mod 60 at place i.
    let cycle: Vec<Vec<i32>> = (0..60)
        .flat_map(|i| {
            let j = (i * 7) % 60;
            let (x, y) = ((j + 1) as i32, ((j + 1) % 60 + 1) as i32);
            if j == 0 { [vec![x, y], vec![-x, -y]] } else { [vec![-x, y], vec![x, -y]] }
        })
        .collect();
    // An even colouring: 9 implied XORs and one written out.
    let (nv, colouring) = even_colouring(9, &[3], 0x2_5a5a);
    for (name, nvars, cls) in [("cycle", 60, &cycle), ("colouring", nv, &colouring)] {
        let cnf = dimacs(nvars, cls);
        let cnf_path = dir.join(format!("{name}.cnf"));
        std::fs::write(&cnf_path, &cnf).unwrap();
        let mut proofs = Vec::new();
        for run in 0..3 {
            let proof = dir.join(format!("{name}-{run}.pbp"));
            let (out, err) = star(&cnf, &["--xor", "--proof", proof.to_str().unwrap()]);
            assert!(out.contains("s UNSATISFIABLE") && err.contains("prover=xor"), "{name}: {out}\n{err}");
            proofs.push(std::fs::read(&proof).unwrap());
        }
        assert!(proofs[1] == proofs[0] && proofs[2] == proofs[0], "{name}: the runs write different proofs; they are in {}", dir.display());
        if let Some(v) = &checker {
            let (ok, said) = verified(v, &cnf_path, &dir.join(format!("{name}-0.pbp")));
            assert!(ok, "{name}: veripb rejects the proof: {said}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Random even-colouring formulas on 5 to 8 vertices with 0 to 3 split
/// edges, variables negated at random and, in one formula of four, one
/// clause removed.  An UNSAT answer has a proof that veripb verifies, and
/// exhaustive search agrees with every answer.  The untouched formulas with
/// an odd number of split edges are all answered UNSAT.
#[test]
#[ignore]
fn random_even_colourings_agree_with_exhaustive_search_and_veripb() {
    let checker = veripb().expect("veripb not found");
    let dir = scratch("random-ec");
    let mut rng = Rng(0x2026_1223_0001);
    let (mut unsat, mut sat, mut unknown, mut odd_intact) = (0, 0, 0, 0);
    for round in 0..400 {
        let n = 5 + rng.below(4);
        let mut split: Vec<usize> = Vec::new();
        for _ in 0..rng.below(4) {
            let e = rng.below(2 * n);
            if !split.contains(&e) {
                split.push(e);
            }
        }
        let flip = if round % 2 == 0 { 0 } else { rng.below(1 << 20) as u64 };
        let (nv, mut cls) = even_colouring(n, &split, flip);
        let touched = round % 4 == 3;
        if touched {
            cls.remove(rng.below(cls.len()));
        }
        let (ans, err) = answer(&dir, &format!("r{}", round), nv, &cls, "--xor", "xor", Some(&checker));
        let has_model = satisfiable(nv, &cls);
        match ans {
            Answer::Unsat => {
                assert!(!has_model, "round {round}: UNSAT on a satisfiable formula: {:?}", cls);
                unsat += 1;
            }
            Answer::Sat(_) => {
                assert!(has_model);
                sat += 1;
            }
            Answer::Unknown => unknown += 1,
        }
        if !touched && split.len() % 2 == 1 {
            assert_eq!(ans, Answer::Unsat, "round {round}: an odd sum not refuted: {err}");
            odd_intact += 1;
        }
    }
    eprintln!("400 even-colouring formulas: {unsat} UNSAT, each proof verified by veripb; {sat} SAT, each model checked; {unknown} left to the engine; {odd_intact} untouched with an odd sum, all UNSAT");
    assert!(odd_intact >= 60 && unsat >= odd_intact && sat + unknown >= 60);
    let _ = std::fs::remove_dir_all(&dir);
}

// ─── Pigeonhole on a bipartite graph ────────────────────────────────────────

/// A pigeonhole on a bipartite graph: `holes_of[i]` lists the holes of
/// pigeon i.  One variable an edge, numbered from 1 in the order of
/// `holes_of`, negated where `flip` has bit v - 1.  The pigeon clauses come
/// first, then the clauses of each hole.
fn graph_php(holes_of: &[Vec<usize>], flip: u64) -> (usize, Vec<Vec<i32>>) {
    let mut next = 0i32;
    let mut into: std::collections::BTreeMap<usize, Vec<i32>> = Default::default();
    let mut cls: Vec<Vec<i32>> = Vec::new();
    for holes in holes_of {
        let mut pigeon = Vec::new();
        for &h in holes {
            next += 1;
            let l = if flip >> ((next - 1) % 64) & 1 == 1 { -next } else { next };
            pigeon.push(l);
            into.entry(h).or_default().push(l);
        }
        cls.push(pigeon);
    }
    for ls in into.values() {
        for i in 0..ls.len() {
            for j in i + 1..ls.len() {
                cls.push(vec![-ls[i], -ls[j]]);
            }
        }
    }
    (next as usize, cls)
}

/// The number of holes that some pigeon has an edge to.
fn holes_used(holes_of: &[Vec<usize>]) -> usize {
    holes_of.iter().flatten().collect::<std::collections::BTreeSet<_>>().len()
}

#[test]
fn the_cook_prover_refutes_a_pigeonhole_with_missing_edges_with_a_veripb_proof() {
    let dir = scratch("graph-php");
    let checker = veripb();
    if checker.is_none() {
        eprintln!("veripb not found: the VeriPB proofs are written and not checked");
    }
    // six pigeons and five holes: holes of three and four literals
    let six: Vec<Vec<usize>> = vec![vec![0, 1, 2], vec![1, 2, 3], vec![2, 3, 4], vec![0, 3, 4], vec![0, 1, 4], vec![0, 1, 2, 3]];
    // a seventh pigeon with a hole of its own: a hole of one literal, and holes of five
    let mut seven = six.clone();
    seven.push(vec![0, 1, 5]);
    // nine pigeons into two wide holes and six narrow ones
    let nine: Vec<Vec<usize>> = (0..9).map(|i| vec![0, 1, 2 + i % 6, 2 + (i + 1) % 6]).collect();
    for (name, holes_of, flip) in [("six", &six, 0u64), ("six-negated", &six, 0x5_a3c9), ("seven", &seven, 0), ("nine-negated", &nine, 0x9_1e6b_55aa)] {
        let (nv, cls) = graph_php(holes_of, flip);
        let (ans, err) = answer(&dir, name, nv, &cls, "--cook", "cook", checker.as_deref());
        assert_eq!(ans, Answer::Unsat, "{name}: {err}");
        assert!(err.contains(&format!("Cook shape pigeonhole with missing edges {}>{}", holes_of.len(), holes_used(holes_of))), "{name}: {err}");

        // The last pigeon gets a hole of its own: as many holes as pigeons.
        // The count over all the pigeons then refutes nothing, and the
        // prover gives no verdict.  ("seven" stays unsatisfiable: six of its
        // pigeons have five holes among them.  That is a limit of the count.)
        let mut roomy = holes_of.clone();
        roomy.last_mut().unwrap().push(100);
        assert_eq!(holes_used(&roomy), roomy.len());
        let (nv, cls) = graph_php(&roomy, flip);
        let (ans, err) = answer(&dir, &format!("{name}-roomy"), nv, &cls, "--cook", "cook", checker.as_deref());
        assert_eq!(ans, Answer::Unknown, "{name}: {err}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The last step of the proof sums the pigeon clauses and the holes'
/// constraints, at most 512 to a `pol` line.  Here the sum has 513, 1,024,
/// 1,025 and 1,399 constraints, so it takes two, three, three and four
/// lines: the lines of 512 or fewer, then one line that sums them.  Pigeon i
/// has edges to the holes i, i + 1 and i + 2, counted around the holes.
#[test]
fn a_final_sum_of_more_than_512_constraints_is_split_and_veripb_verifies_the_proof() {
    let dir = scratch("long-sum");
    let checker = veripb();
    if checker.is_none() {
        eprintln!("veripb not found: the VeriPB proofs are written and not checked");
    }
    for (pigeons, holes, lines) in [(257usize, 256usize, 2usize), (513, 511, 3), (513, 512, 3), (700, 699, 4)] {
        let holes_of: Vec<Vec<usize>> = (0..pigeons).map(|i| vec![i % holes, (i + 1) % holes, (i + 2) % holes]).collect();
        let (nv, cls) = graph_php(&holes_of, 0x9_1e6b_55aa);
        let cnf = dimacs(nv, &cls);
        let cnf_path = dir.join(format!("p{pigeons}-h{holes}.cnf"));
        let proof = dir.join(format!("p{pigeons}-h{holes}.pbp"));
        std::fs::write(&cnf_path, &cnf).unwrap();
        let (out, err) = star(&cnf, &["--cook", "--proof", proof.to_str().unwrap()]);
        assert!(out.contains("s UNSATISFIABLE") && err.contains(&format!("Cook shape pigeonhole with missing edges {pigeons}>{holes}")), "{pigeons} into {holes}: {out}\n{err}");
        // the `pol` lines after the last division are the final sum
        let text = std::fs::read_to_string(&proof).unwrap();
        let sum = text.rsplit(" d ;\n").next().unwrap();
        assert_eq!(sum.lines().filter(|l| l.starts_with("pol ")).count(), lines, "{pigeons} into {holes}");
        if let Some(v) = &checker {
            let (ok, said) = verified(v, &cnf_path, &proof);
            assert!(ok, "{pigeons} into {holes}: veripb rejects {}: {said}", proof.display());
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Random pigeonholes on bipartite graphs: 4 to 12 pigeons with 3 to 6
/// edges each into 3 to 9 holes, variables negated at random and, in one
/// formula of four, one binary clause removed or one added.  An UNSAT answer
/// has a proof that veripb verifies; up to 24 variables exhaustive search
/// agrees with it.  The untouched formulas with fewer holes than pigeons are
/// all answered UNSAT.
#[test]
#[ignore]
fn random_graph_pigeonholes_agree_with_exhaustive_search_and_veripb() {
    let checker = veripb().expect("veripb not found");
    let dir = scratch("random-php");
    let mut rng = Rng(0x2026_1223_0002);
    let (mut unsat, mut unknown, mut searched, mut fewer_intact, mut by_the_count) = (0, 0, 0, 0, 0);
    for round in 0..600 {
        let pigeons = 4 + rng.below(9);
        let n_holes = 3 + rng.below(7);
        let holes_of: Vec<Vec<usize>> = (0..pigeons)
            .map(|_| {
                let keep = (3 + rng.below(4)).min(n_holes);
                let mut hs: Vec<usize> = (0..n_holes).collect();
                while hs.len() > keep {
                    hs.remove(rng.below(hs.len()));
                }
                hs
            })
            .collect();
        let flip = if round % 2 == 0 { 0 } else { (rng.below(1 << 31) as u64) << 31 | rng.below(1 << 31) as u64 };
        let (nv, mut cls) = graph_php(&holes_of, flip);
        let touched = round % 4 == 3;
        if touched {
            if rng.below(2) == 0 {
                cls.remove(pigeons + rng.below(cls.len() - pigeons));
            } else {
                let (a, b) = (1 + rng.below(nv) as i32, 1 + rng.below(nv) as i32);
                cls.push(vec![if rng.below(2) == 0 { a } else { -a }, if rng.below(2) == 0 { b } else { -b }]);
            }
        }
        let (ans, err) = answer(&dir, &format!("r{}", round), nv, &cls, "--cook", "cook", Some(&checker));
        assert!(!matches!(ans, Answer::Sat(_)), "round {round}: the Cook prover has no model to give");
        if nv <= 24 {
            searched += 1;
            assert!(ans != Answer::Unsat || !satisfiable(nv, &cls), "round {round}: UNSAT on a satisfiable formula: {:?}", cls);
        }
        if !touched && holes_used(&holes_of) < pigeons {
            assert_eq!(ans, Answer::Unsat, "round {round}: fewer holes than pigeons, not refuted: {err}");
            fewer_intact += 1;
        }
        if ans == Answer::Unsat {
            unsat += 1;
            by_the_count += err.contains("Cook shape pigeonhole with missing edges") as usize;
        } else {
            unknown += 1;
        }
    }
    eprintln!("600 pigeonholes on bipartite graphs: {unsat} UNSAT, each proof verified by veripb, {by_the_count} of them by the new shape; {unknown} left to the engine; {searched} checked by exhaustive search; {fewer_intact} untouched with fewer holes than pigeons, all UNSAT");
    assert!(fewer_intact >= 100 && unsat >= fewer_intact && by_the_count >= 100 && unknown >= 100 && searched >= 50);
    let _ = std::fs::remove_dir_all(&dir);
}

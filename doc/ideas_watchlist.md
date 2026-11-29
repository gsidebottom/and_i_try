# Ideas that become promising if satsuma fails their instances

Started 2026-10-04 during the SC2022 anniversary duo run (satsuma vs
hydra_circuit_satsuma, `tools/gbd/duo.py`). Each idea is a new hydra stage or
an extension of one, aimed at instances the 2022 field could not solve.
An idea only pays where satsuma also fails, because satsuma already cracks
much of what beat 2022 (php-025-024 in 0.36 s, x2_128 in 0.43 s, both
unsolved by all 28 solvers in 2022). So each idea has a watchlist of
instances, and the duo run decides it as it goes:

```bash
tools/gbd/watchlists.py
```

prints, per idea, how many of its instances satsuma has reached, solved and
failed, each failure with the 2022 field's record. The lists are in
`tools/gbd/watchlists_anni_2022.json`, built from the stage scan
(`doc/data/anni_2022_stage_scan.md`) and the SC2022 detailed results.

## 1. Cook prover recognisers for more pigeonhole encodings (113 instances, 56 unsolved in 2022)

The Cook prover decides pigeonhole, RoundRobin, embedded pigeonhole,
clique-coloring and mutilated chessboard in milliseconds with a VeriPB
certificate, but does not recognise three encodings in its own families:
relativized pigeonhole (`rphp*`, `a_/e_/ae_rphp*`), two pigeons per hole
(`tph*`), and the anniversary set's clique-coloring variants (`clqcolor*`,
`fclqcolor*`; the 2026 `clqcl` encoding is recognised). All are cardinality
contradictions with polynomial cutting-planes refutations, so the
certificate machinery carries over. Risk: satsuma's symmetry breaking is
strong on pigeonhole (it solved both rphp/tph-family instances reached so
far). Promising if it fails several of the 56.

## 2. An algebraic multiplier-miter stage (23 instances, all unsolved in 2022)

Equivalence miters of two multiplier architectures with explicit partial
products (`eq*sp*bp*`, `ak*booth*`, `custmul*`, `lec_mult*`): detectable as
circuits (gate extraction defines nearly every variable), hard for CDCL,
untouched by the circuit stage (no hidden products to recover) and by
ABC's rewriting and fraiging. The known method is algebraic: show both
circuits compute the same polynomial (Kaufmann and Biere's AMulet), with
algebraic certificates (Practical Algebraic Calculus), which would need
translating to a competition checker format. A sizeable build. First data
point: satsuma times out on eqspwtrc16bparrc16 (2022: 0/28).

## 3. A bounded local-search stage (35 satisfiable instances)

Satisfiable instances a walk-heavy 2022 solver (kissat-els, LSTech_Maple,
the HyWalk solvers) solved at least ten times faster than the rest, or
nearly alone: sgen3/sgen4, vmpc, Schur, rbsat and others. Walking heavily
everywhere loses (kissat-els-v1 finished 34th of 52 in 2022, PAR-2 145
points worse than its base), so the stage would be capped, on small
formulas only, and pays about 1.9 PAR-2 points per rescued instance against
the cap's cost on every instance (`doc/data/local_search_in_sat_competitions.md`).
Our CaDiCaL exposes the walker (`walkeffort`, `walkmaxeff`,
`walkredundant`); the satsuma image's kissat is built without options. First
data point: satsuma times out on sgen4-sat-280-8 (2022: kissat-els-v1 168 s).

## 4. Withdrawn: "near-complete parity systems" (21 instances)

**Corrected 2026-11-27.** This idea described the `*.mis-N.debugged`
instances as parity formulas with one clause removed. That was never
checked and is wrong. They are derived encodings about a hundred times the
size of their originals (marg6x6: 156 variables and 800 clauses; its
`.mis-119.debugged`: 18,601 variables and 37,462 clauses), made almost
entirely of implication rules (`a and b -> c`, `a -> b`) with a few hundred
positive binary clauses, and no parity constraint survives in them. The
anniversary set has 56, built from many families (aim, dubois, hole,
mosoi-289, pret, sgen, Urquhart, pmg, ...): satsuma solved 12 and timed out
on 44, every known verdict is UNSAT, and 46 were unsolved by all of 2022.
Three are in the scored 2026 list, unsolved by all 33 entrants. What they
encode is not established here, so there is no tactic to propose; the
Gaussian-elimination idea does not apply.

## 5. Equivalence chains (10 instances, all unsolved in 2022)

`equilarge_l*` and `equilarge_m*`: chains of equivalences the XOR stage
does not decide in their present encoding. Needs a look at the encoding
first. First data point: satsuma times out on equilarge_l5.

## Candidates from the scored 2026 list (2026-11-27)

The list the 2026 main track was scored on
(`doc/data/sc2026_selection_erratum_2026-11-27.md`) has a cluster of
satisfiable, algebraically structured families on which the winner
(satsuma-iter+kissat) scores zero. Each instance is worth 25 PAR-2 points
on that 400-instance list. Structure read from the instances and from the
2026 proceedings (DOI 10.34726/12919); "winner" is its official result.

| tactic | family | instances | winner solved | who solves them | status here |
|---|---|---|---|---|---|
| Gaussian elimination over GF(3) | linear-equations (Green): 400 one-hot ternary variables, 360 equations of 4 variables mod 3, planted solution | 12, all SAT | 0 | only LymphoSAT, 0 s | built 2026-11-28: the `linmod` tactic of `hydra_star_satsuma`, any prime modulus, all 12 in 0.09 to 0.17 s; UNSAT answers carry a LINP certificate with a Lean-verified checker (`doc/hydra_star.md`) |
| exhaustive simulation of a circuit with few inputs | xor-shifting (Yang et al.): a 32-bit unknown through 14 to 16 Xorshift32 rounds joined by + and XOR; every clause belongs to an XOR, AND or OR gate and variables minus gates = 32 in all 11 | 11, all SAT | 0 | kissat-sup, 190 to 1,580 s | built 2026-11-28: the `sim` tactic, all 11 in 1.5 to 106 s on four efficiency-core threads, models checked |
| the same, with side clauses as constraints | par32-4-c: variables minus gates = 32, 247 clauses outside gates | 1 (+ par32-4), SAT | 0 | 5 to 7 entrants, 730 to 1,650 s | built 2026-11-28: `sim` solves par32-4-c in 6 s and par32-4 in 40 s (constants substituted into the gates: 89 undefined variables become 32) |
| XOR recovery modulo subsumption, then enumeration of a small solution space | two-trees-1023v (Pakin): 857 complete 3-XORs and 165 whose fourth clause is replaced by a binary clause subsuming it | 1, SAT | 0 | only LymphoSAT, 0 s | built 2026-11-28 in the XOR stage (logic b2dfcfb): solved in 0.01 s, model checked; in the stage rerun on the scored list (2026-11-29, and_i_try d4143b3) SAT in 3.7 ms, hydra_circuit_satsuma's third unique answer |
| decoding (information-set decoding) | mdp-32-11-sat (parity with noise: XORs plus a cardinality bound); syndrome-decoding SDP_n_t (n = 96 to 140 error bits, weight at most 14 to 19, parities encoded with sorting networks, so no XOR clauses) | 1 + 5 the winner failed, SAT | 0 of those | LymphoSAT (mdp); 0 to 13 entrants (SDP) | mdp built 2026-11-28 without decoding: the instances are circuits with 32 to 36 inputs (XORs on four variables, counter cells), and `sim` sweeps them: mdp-32-11-sat SAT in 25 s. SDP not started |
| XOR stage as it is | lights-out (Biere et al.) | 7 | 5 | most entrants, slowly | decided in 2 to 41 ms; in the paired run (2026-11-28) the two the winner failed are hydra_circuit_satsuma's only unique answers, but the run's binary gave the totalizer one no certificate (fixed in logic 2e489ca); in the stage rerun (2026-11-29) all seven are certified, and two-trees-1023v is a third unique answer (see the hydra_satsuma paper, section 5) |

Certificates: all of these are satisfiable, so the model is the
certificate and no proof format is involved. Update 2026-11-28: the
unsatisfiable mdp-32-12-unsat, mdp-32-14-unsat and mdp-36-10-unsat, on which
no entrant gave a checked answer (the experimental kissat-sup answered the
first two without a proof, in 936 and 1,722 s), are answered UNSAT by the
`sim` sweep in 52, 104 and 1,133 s with ESIM certificates
(doc/hydra_star.md), a format the competition does not accept yet.

Arithmetic equivalence (multiplier-circuit-miters 12, datapath 6, hard-cep
1): the winner solves 15 of 19 but needs a median of 4,300 to 4,500 s, so a
fast tactic would be worth 5 to 6 points an instance in time alone. The
miters have 28 to 35 undefined variables. Update 2026-11-28: `sim` exhausts
all 19 and writes ESIM certificates, all 19 verified by the Lean checker
(the four datapath instances with gates of four inputs read as cells of
five variables). ESIM is not a format the competition accepts, so for the
competition as it is an algebraic or cutting-planes proof is still the
route (idea 2 above).

LymphoSAT (Green, AI track) is the same design as hydra: 126 agent-written
family solvers in front of Kissat 4.0.2 with VeriPB certificates, including
GF(2) elimination with full-adder proofs, pigeonhole variants (PHP, fPHP,
tPHP, rPHP), Fermat factoring and the GF(3) solver. It solved 28 instances
the winner did not and lost 53 the winner solved, because its fallback is
plain Kissat.

## Not on the list

The circuit stage applies to nothing in this set (its encoding entered the
competitions in 2025), and the cryptographic and hidden-weighted-bit
circuits are hard by design, with no known circuit method.

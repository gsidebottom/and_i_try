# `proof` — verified checkers for the hydra solvers' certificate formats

A Lake project with two certificate checkers, each an executable written in
Lean 4 together with a theorem that it accepts only unsatisfiable formulas:
LINP, for the `linmod` tactic of `hydra_star_satsuma`, and ESIM, for its
`sim` tactic. Both formats and the solver are described in
[`doc/hydra_star.md`](../doc/hydra_star.md). The logic repo's proofs about
matrix-multiplication schemes (`Mm`, `Probe48`) did not move here.

| result | module | status |
|---|---|---|
| the LINP checker accepts only unsatisfiable formulas: `Linp.check_sound` | [`Linp/Sound.lean`](Linp/Sound.lean), [`Linp/Basic.lean`](Linp/Basic.lean) | proved |
| the ESIM checker accepts only unsatisfiable formulas: `Esim.check_sound` | [`Esim/Sound.lean`](Esim/Sound.lean), [`Esim/Basic.lean`](Esim/Basic.lean) | proved, core Lean only |

## Reproduce

Requires [`elan`](https://github.com/leanprover/elan) (the Lean version
manager); the toolchain ([`lean-toolchain`](lean-toolchain), currently
Lean 4.33.0) and the exact Mathlib commit
([`lake-manifest.json`](lake-manifest.json)) are pinned. Only
`Linp/Sound.lean` needs Mathlib.

```sh
lake exe cache get      # fetch prebuilt Mathlib oleans (no local Mathlib build)
lake build              # the two libraries, the two checkers, the #print axioms audits
```

A successful `lake build` *is* the verification: Lean's kernel accepts
the proof terms.

## LINP: a verified checker for a SAT proof format

A LINP certificate shows that a CNF formula is unsatisfiable because its
clauses contain a system of linear equations modulo `p` with no solution.
The `linmod` tactic of the `hydra_star_satsuma` solver writes it; the format
and the solver are described in
[`doc/hydra_star.md`](../doc/hydra_star.md).

- [`SatCert/Cnf.lean`](SatCert/Cnf.lean) — what the theorem is stated in:
  `Cnf`, `Assignment`, `Satisfies`, `Unsatisfiable`. A dozen lines, core
  Lean only, shared by every checker here.
- [`Linp/Basic.lean`](Linp/Basic.lean) — the certificate `Cert` and the
  executable checker `Linp.check`. Core Lean only.
- [`Linp/Sound.lean`](Linp/Sound.lean) — the theorem

  ```lean
  theorem check_sound (f : Cnf) (c : Cert) (h : check f c = true) : Unsatisfiable f
  ```

  No `sorry`; depends on `propext, Classical.choice, Quot.sound`, printed by
  the build.
- [`LinpCheck.lean`](LinpCheck.lean) — the command-line front end,
  `linp_check FORMULA.cnf CERTIFICATE`. The DIMACS reader
  ([`SatCert/Dimacs.lean`](SatCert/Dimacs.lean)) is trusted and is written to
  return only clauses of the file; the certificate reader is not trusted,
  since the theorem holds for every certificate.
- [`Linp/examples`](Linp/examples) — three certificates that verify and ten
  that must be rejected, with `check.sh`.

```bash
lake build Linp linp_check
```

```bash
sh Linp/examples/check.sh
```

## ESIM: a verified checker for exhaustive simulation

An ESIM certificate shows that a CNF formula is unsatisfiable because its
clauses spell out a circuit with few inputs and no input pattern passes
every clause. The `sim` tactic of `hydra_star_satsuma` writes it; the format
is in [`doc/hydra_star.md`](../doc/hydra_star.md).

- [`Esim/Basic.lean`](Esim/Basic.lean) — the certificate and the executable
  checker `Esim.check`: it verifies the constants and the gates (truth
  tables of up to four arguments) against the clauses, then evaluates the
  gates on every input pattern, 2^14 patterns at a time as bitwise
  operations on arbitrary-precision naturals, the blocks in 64 parallel
  tasks. Core Lean only.
- [`Esim/Sound.lean`](Esim/Sound.lean) — the theorem

  ```lean
  theorem check_sound (f : Cnf) (c : Cert) (h : check f c = true) : Unsatisfiable f
  ```

  No `sorry`; depends on `propext, Classical.choice, Quot.sound`; imports
  nothing beyond Lean's core library, so it builds in seconds without
  Mathlib.
- [`EsimCheck.lean`](EsimCheck.lean) — `esim_check FORMULA.cnf CERTIFICATE`.
- [`Esim/examples`](Esim/examples) — nine certificates that verify and
  thirteen that must be rejected, with `check.sh` and the generators of the
  formulas (adder miters, parity with noise as in the competition's mdp
  family, and a miter with a gate of four inputs).

```bash
lake build Esim esim_check
```

```bash
sh Esim/examples/check.sh
```

The 15 arithmetic-equivalence certificates the solver wrote for the SAT
Competition 2026 list, 28 to 34 inputs and up to 2,881 gates, check in 6 to
484 s each on one thread.

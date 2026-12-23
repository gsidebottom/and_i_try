# cones: cone supports and linear rank under the sim tactic's reading

A measurement, not a solver.  For a formula, under the reading the sim
tactic (`src/hydra_star/sim.rs`) would use, it reports for every
constraint the set of inputs its cone depends on, the GF(2) rank of the
linear constraints on the inputs, and, on request, the sweep of the
smallest cones as sub-formulas.  It answers whether sweeping or composing
sub-circuits can decide an instance the whole-formula sweep cannot.

- `gen.py` writes `src/sim_cones.rs`: the sim module of the checkout
  without its tests, `read_plan` (the start of `solve` up to its choice of
  a reading, with `src/tail.rs`), and `src/cones_impl.rs` included, so the
  copy sees the module's private items and reads a formula exactly as the
  solver does.  Run it before `cargo build --release`.
- `cones --xz FILE.cnf.xz --name N --hash H` prints one JSON line a
  reading: `main` (as `solve` chooses) and `third` (from the constants with
  the cap `--third-cap`, default 4096).  Fields: the gates, the reading, the
  inputs, constants and constraints, the histogram of cone supports (at
  most 20 / 40 / 64 / 128 / 256 / 512 inputs / more), the most constraints
  jointly within `--max-inputs` (default 40), the inputs some constraint
  reaches, the linear equations on the inputs and their rank.  With
  `--sweep K` the K smallest distinct cones within the limit and the joint
  cone are swept as sub-formulas (the cone's gates and constraints, the
  constants as units) through the sim tactic; a refutation refutes the
  formula, and its certificate and sub-formula go to `--cert-dir`; the
  sub-formula of every cone the sweep does not satisfy goes there too.
- `run77.sh OUTDIR [PARALLEL]` runs the 77 open instances of the scored
  2026 list (`doc/competition/tactix_pilot_2026-12-21/instances.jsonl`),
  `sweep77.sh MEASURED OUTDIR [PARALLEL] [MAX_INPUTS] [K]` the sweep stage
  on the non-SAT instances with a cone within the limit, both at
  background priority and resumable; `summary.py OUTDIR [SWEEPDIR...]`
  writes the table.
- 5 unit tests: `cargo test --release`.

## Result of 2026-12-22 (`results_2026-12-22/`)

Reading main, on the 77 open instances (19 SAT, 51 UNKNOWN, 7 UNSAT):

- 33 have no gates: every variable is an input, every clause a constraint.
- 44 have gates; 42 have a constraint whose cone is within 40 inputs, but
  those are short clauses over inputs or constraints over constants (0 or
  1 input).  The hard constraints of the circuit-like instances have cones
  of 196 to 1,520 inputs: smulo128 one constraint over all 256 inputs,
  128.smt2 largest cone 196 of 300, 168.smt2 256 of 400, MM-23 smallest
  cone 60 and largest 254 of 529, StConn_7_128 1,520 of 1,520, AProVE07-26
  1,325 of 1,329.  mp1-Nb7T08: each of its 637 constraints has 24 inputs,
  their union is all 216.
- The inputs some constraint reaches are all the inputs, on every instance.
- Linear rank 0 everywhere but three shuffling instances with rank 1 (a
  unit on a linear variable); 38 of 3,923 inputs under the third reading of
  AProVE07-26.
- Sweeps: 297 cones on the 32 non-SAT instances with a cone within 30
  inputs (8 smallest distinct + the joint one each) and on MM-23 and
  AProVE07-26 under the third reading: 118 satisfiable by a model the
  tactic found, 178 sub-formulas without gates, 1 over the cap.  kissat
  decides 178 of the 179 written sub-formulas satisfiable in under 120 s;
  the last is the joint cone of the SHA-1 preimage instance, 204,286
  clauses, which the instance's model satisfies.  No refutation.

Composing sweeps of sub-circuits has no target on this list: where cones
are small they are satisfiable alone, where constraints are hard their
cones are wide, and no input is outside every cone.  The full run
directories are `/Users/greg/projects/sat_benchmarks/runs/cones_2026-12-22`
and `cones_sweep2_2026-12-22` (the sub-formulas).  The first pass took 59
minutes for 76 instances, 4 at a time at background priority on a machine
at load 40; the 332 MB formula as-p147 needed 1,120 s on its own.

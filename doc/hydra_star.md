# hydra_star_satsuma

`hydra_star_satsuma` is `hydra_circuit_satsuma` with more tactics in front of
the engine and one switch per tactic. A tactic recognises one kind of
structure in a CNF and decides the formula by a method made for it. Where no
tactic applies the formula goes to satsuma-iter and kissat unchanged.

State on 2026-11-28: two new tactics, `linmod` and `sim`, and two new
certificate formats, LINP and ESIM, each with a checker whose soundness is
proved in Lean. LINP's refutations are also written as VeriPB proofs, which
the competition accepts.

## Running it

```
hydra_star_satsuma [--cook] [--factoring] [--xor] [--circuit] [--linmod] [--sim]
                   [--no-<tactic>] [--all] [--none]
                   [--sim-threads N] [--sim-max-inputs N] [--sim-max-work W]
                   [--linmod-proof pbp|linp] [--no-sim-unsat]
                   [--proof FILE] [-t SECONDS] < formula.cnf
```

With no tactic named, all are on. Naming tactics switches on only those.
`--no-<tactic>` switches one off. `--all` and `--none` are explicit.
`sat -b hydra_star_satsuma` is the same solver. Every other option is `sat`'s.

The log names what decided the formula and how the answer is certified:

```
c hydra_star_satsuma: tactics: cook factoring xor circuit linmod sim
c hydra_star_satsuma: profile: 1200 vars, 21040 clauses, by length {2:1200 3:400 4:19440}, 0 mixed-polarity, 0 units (0.2ms)
c hydra_star_satsuma: prover=linmod
c hydra_star_satsuma: proof-format=witness
```

`proof-format` is `witness` for a model, `pbp`, `drat`, `linp` or `esim` for
a refutation, and `none` when an UNSAT answer has no certificate.

## The tactics

| flag | structure | method | SAT | UNSAT certificate |
|---|---|---|---|---|
| `--cook` | pigeonhole-type shapes | Cook's cutting-planes refutations | | VeriPB |
| `--factoring` | a multiplier pinned to a product | factoring the number | model | none; the engine is asked for a proof |
| `--xor` | parity constraints | Gaussian elimination over GF(2) | model | VeriPB, Gocht and Nordström's construction |
| `--circuit` | hidden multipliers | certified re-encoding, then the engine | model | DRAT |
| `--linmod` | linear equations modulo a prime p over one-hot variables | Gaussian elimination over GF(p) | model | VeriPB, or LINP |
| `--sim` | a circuit with few inputs | exhaustive simulation, 64 patterns a word | model | ESIM |

The first four are the stages of `hydra_circuit_satsuma`. They run from
`sat`'s pipeline and are unchanged apart from their switches and one change
of 5 December, which `hydra_circuit_satsuma` has too. With a proof asked
for, the Cook prover, the XOR stage and the circuit stage answer UNSAT only
once the whole proof is in the file. Where the file cannot be created or
written, they remove it and give no verdict, and the formula goes on to the
later tactics and the engine. Until then:

- The Cook prover ended the run with no answer where the file could not be
  created. The circuit stage did so where it could not create its work
  files, and answered UNSAT, with a warning, where it could not copy its
  certificate to the file.
- Where the last bytes could not be written, all three answered UNSAT with
  a short or empty file. The writers of the Cook prover and the XOR stage
  did not flush. CaDiCaL's proof writer, whose file is most of the circuit
  stage's certificate, checks neither its writes nor its `fclose`: on a
  full disk the stage's probe copied an empty certificate. The C++ shim in
  `src/cadical/` now opens and closes that file itself and reports a failed
  write (`Solver::close_proof`).

The last two are in `src/hydra_star/` and run first.

### Detection: one pass

`Profile::scan` reads the clauses once and records the number of clauses by
length and number of negative literals, by length and parity of negations,
the all-positive and all-negative counts, and the unit clauses. Each tactic
has a predicate on the profile that must hold for it to apply:

- `linmod_possible`: no clause of mixed polarity, no unit, every positive
  clause of one prime length p of at least 3, at least two of them, and a
  negative clause.
- `sim_possible`: at most a million clauses, one of three literals, and
  enough short clauses to define all but 40 of the variables. A gate defines
  one variable and uses a clause of three literals or two of two, so there
  are at most `threes + twos / 2` gates. Where there are unit clauses the
  count proves nothing and is skipped.
- `xor_possible`: a unit clause, or for some k at least 2^(k-1) clauses of
  length k whose negations share a parity. The XOR stage is skipped when it
  fails. The predicate also holds wherever the stage's rule of 23 December
  can apply: that rule needs eight clauses of three literals, and of eight
  such clauses four share a parity of negations.

Only a tactic the profile admits looks at the clauses again. On the 37
instances of the five families below the pass took 0.1 ms at the median and
0.3 ms at most, and a tactic that then found it did not apply took under
5 ms.

### linmod

The encoding it recognises is the SAT Competition 2026 "linear-equations"
family of Harrison Green: a variable with p values is p Boolean variables
under an at-least-one clause, and an equation is one all-negative clause per
tuple of values that violates it. The tactic reads the variables off the
positive clauses. The negative clauses on one set of variables forbid some
tuples; the tuples left must be exactly the solutions of linear equations,
which is decided by spanning their differences and counting. It eliminates
over GF(p). A consistent system gives a model. An inconsistent one gives the
multipliers that sum the equations to `0 = c` with c not 0. The solver checks
that refutation itself before it answers, and writes it as a VeriPB proof,
or as a LINP certificate with `--linmod-proof linp`.

At-most-one clauses may be present and are not needed for either answer, nor
for the VeriPB proof (below). linmod writes LINP only with
`--linmod-proof linp`; until 5 December it wrote LINP where they were missing.
With a proof asked for, linmod answers UNSAT only once its certificate is in
the file. Where the file cannot be created or written, it removes the file,
gives no verdict, and the formula goes on to the later tactics and the
engine, as after the XOR stage; until 5 December it answered UNSAT with
`proof-format=none`.

### sim

Where every variable is the output of a gate that the clauses spell out, the
only freedom is in the variables no gate defines, and with few of them every
pattern can be tried.

- Gates are read off the clauses: a complete XOR on two to four variables,
  or an AND/OR of two literals with its three clauses. A three-variable XOR
  also counts when one of its four clauses is missing and a clause on two of
  that clause's literals is there instead.
- Table gates are read from the clauses no XOR or AND/OR gate took: a set
  of at most five variables over which some variable is a function of the
  others. It is one when, under every assignment of the others, a clause
  inside the set contains it and every literal the clause has on the others
  is false, so that the clause forces it. The tactic keeps the function as
  a truth table, which gives the gate its name. The counters of cardinality
  encodings are made of table gates, and the gates of four inputs of the
  datapath instances are table gates. A table gate's clauses that say more
  than its function stay constraints. Until 1 December the solver's log,
  its source and these notes called a table gate a cell; the logs and
  records of the runs before that day have that word.
- Orientation is by peeling. A gate that has a variable occurring in no
  other remaining gate defines that variable and is removed, to be evaluated
  after the rest. Any variable of an XOR will do; for an AND/OR it must be
  the output, and for a table gate a variable that is a function of the others. This does not depend on how the variables are numbered, which
  matters on shuffled instances. Gates left when none qualifies become
  constraints.
- A variable no gate defines is an input, unless unit propagation fixes it:
  then it is a constant.
- Pinned gates are definitions too. With the constants substituted, an XOR
  whose output is pinned makes one input a function of the other, and an
  AND with an input known true is an equivalence that can be read either
  way. The tactic orients the gates both as written and with the constants
  substituted, and keeps the reading with fewer inputs, and on a tie the one
  with fewer constraints.
- Since 22 December: where both readings need more inputs than the limit,
  a third orients the gates as written from the constants (the section on
  that reading below).
- Unit clauses and clauses in no gate, of any length, are constraints.
- The sweep may cost up to 1.25e9 word operations a thread for each second
  of the time limit, 6.25e12 at 5000 s (`sim::WORK_PER_SECOND`; 5000 s
  where there is no time limit). That is half the slowest rate of the
  complete sweeps of the run of 30 November on performance cores, 2.5e9 a
  second, so a sweep at the limit takes half the time limit there.
  `--sim-max-work` sets the limit. A circuit that needs more is left to the
  engine. The count is the sweep's own: the gates and constraints it
  evaluates at each block. Until 6 December the limit was 2e8 a second, at
  most 10^12: 3 to 7 minutes (the section on the work limit below).
- The sweep evaluates 64 patterns a word, in blocks of 128 words for each
  variable. Since 30 November it goes from block to block and evaluates
  only the gates that depend on the input that changed (below).

`doc/hydra_star_satsuma_solver.pdf`, section 3.2, follows the tactic on
worked examples, with figures and the measured cost of the sweep. It also
gives the ESIM format line by line, the checkers' five checks, and
certificates that pass and that fail, all in
`doc/hydra_star_satsuma_solver_examples/`.

A pattern that passes every constraint gives a model, and the solver checks
the model against every clause before it answers SAT. So a wrong recognition
can cost time and cannot produce a wrong SAT.

When no pattern passes, the formula is unsatisfiable, and the tactic has an
ESIM certificate of that: what it took for constants, inputs, gates and
constraints, each tied to clauses of the formula. The solver does not answer
at once. It holds the certificate while the tactics whose proofs the
competition accepts try, and answers UNSAT with it where they decline,
instead of handing the formula to the engine. With a proof asked for, it
answers only once the certificate is in the file. Where the file cannot be
created or written, it removes the file, gives no verdict, and the formula
goes on to the engine, as after linmod and the XOR stage; until 5 December
it answered UNSAT with `proof-format=none`. `--no-sim-unsat` switches the
answer off.

The default is one thread, because the competition counts CPU time.

#### The reading from the constants

Since 22 December (`from_constants` in `src/hydra_star/sim.rs`).

Peeling starts at a variable that no gate reads. A circuit whose inputs and
outputs are both pinned by unit clauses has no such variable among its free
variables. As written, peeling then starts at the pinned variables of both
ends, and where the two orientations meet a gate defines a constant and its
own output is left an input. With the constants substituted, a table gate
with a constant among its variables is no gate any more, its clauses are
constraints, and peeling has no start and gives gates up; a gate given up
that was no constraint of the circuit costs an input.

`preimage_80r_486m_160h_seed_306` of the scored 2026 list is such a
circuit: SHA-1, with unit clauses on 486 of the 512 message bits, on the
initial state and the round constants, and on the 160 bits of the hash. 26
message bits are free. The tactic reads all 55,308 gates. As written the
reading has 748 inputs, with the constants substituted 808, and until 22
December the tactic did not apply.

The third reading orients the gates as written:

- A variable is known when it is a constant, an input, or defined by a
  gate. At the start the constants are known.
- A gate with exactly one unknown variable, which it may define, defines
  it. This is repeated.
- What a gate may define. An AND/OR gate defines its output, and a table
  gate in which one variable only is a function of the others defines that
  variable. An XOR on three or four variables is the sum of an adder when
  exactly one of its variables has all the others among the inputs of one
  AND/OR gate or one such table gate, the adder's carry: the XOR defines
  that variable. The variables that these three kinds of gate define are
  the gate outputs. No other gate defines a gate output.
- When no gate has exactly one unknown variable that it may define, and a
  variable is unknown, one unknown variable becomes an input. A variable
  that is not a gate output goes before one that is, because a gate output
  that becomes an input leaves its gate a constraint. Next goes the
  variable with the most gates that have two unknown variables, it and one
  that the gate may define. Ties go to the variable in more gates that have
  a known variable, then to the lower number.
- A gate whose variables all became known without it defining one is a
  constraint. It is dropped where each of its clauses has a literal that
  the constants make true.
- The variables are evaluated in the order in which they became known. The
  reading gives up when it needs more inputs than the limit.

The restriction on what a gate may define is what makes the count right.
On the SHA-1 formula the reading takes 44 inputs without it, 43 with the
restriction for AND/OR and table gates alone, and 26 with both parts. An
XOR that is read against its adder makes a carry known before the carry's
own gate can define it; that gate is then a constraint and one more
variable an input.

The reading is tried only where the other two are both over the input
limit, so a formula that either of them admits is read as before. The log
line of a formula it reads ends with `[gates oriented from the constants]`.
The certificate has the gates as written, the constants among their
arguments, as the reading as written always had: nothing changes in the
ESIM format or in the checkers.

Measured on 21 December, on a machine that other jobs kept at a load
average over 150, so the seconds are upper bounds:

- The SHA-1 formula: 26 inputs, 5 message bits and 21 bits of later words
  of the message schedule, 5,748 constants and 160 constraints. The
  constraints are XOR gates on three variables, one of them a constant; by
  the structure of SHA-1 they are the sums of the last five rounds, which
  the pinned hash fixes. The sweep meets a model at pattern 2.281e7
  of 6.711e7 after 5.5 s on one thread; the whole run of
  `hydra_star_satsuma` takes 4.7 s of CPU time. The model satisfies all
  224,197 clauses, by the solver's own test and by a second program
  (`doc/competition/tactix_pilot_2026-12-21/modelcheck.rs`). A complete
  sweep would cost 4.28e10 word operations. In the second full run satsuma
  and `hydra_star_satsuma` both ran out of 5000 s on this formula, and the
  index of the scored list has no answer for it.
- The 199 formulas of the scored list on which the tactic ran in the
  second full run, read by the tactic alone before and after the change
  (two copies of `tools/prototypes/simab`, the sweep stopped at its first
  block): 198 give the same line, that is the same number of inputs and
  the same word operations of the sweep or the same reason not to apply.
  The one that differs is the SHA-1 formula.
- The 11 of those formulas that the run refuted with a sweep of under 2e10
  word operations, swept in full before and after: the 11 certificates are
  the same byte for byte.
- The cost of trying the third reading: on the 143 formulas to which the
  tactic applies neither before nor after, reading takes 98.6 s of CPU time
  in all in place of 96.3 s, and 0.28 s more at most on one formula.
- Three unsatisfiable formulas of the kind of the test below, of 6, 14 and
  14 inputs, on which the solver's log line names the third reading: the
  checker verified with Verus and the checker proved in Lean both answer
  `s VERIFIED UNSAT` on the three certificates.

Tests: `a_circuit_pinned_at_both_ends_is_read_from_its_constants` in
`src/hydra_star/sim.rs` builds words added one after the other to a
constant, pinned at both ends, with the later words derived from the first
two by XOR gates as in a message schedule, and 6 free bits. Before the
change the tactic answered `7 undefined variables, over the input limit of
6`. Now it finds the model with 6 inputs, and on a target state that no
value of the free bits gives it has a certificate that the verified
checker accepts, sweep included. `cargo test --release` on 22 December:
472 tests pass, none fails, 23 are ignored (benchmarks and the test that
needs VeriPB); the build has no warning.

Not done: the third reading is not tried where one of the other two is
within the input limit and it would need fewer inputs; no formula of the
second full run shows whether that case occurs. An XOR in no adder is
still read in either direction, so a circuit of XOR and AND gates that are
not adders can take more inputs than it has.

#### The sweep from block to block

Until 30 November the sweep evaluated every gate at every block. A block is
the patterns of 6 + l inputs, 2^l words for each variable, and the other
inputs are fixed in it. Now:

- A gate depends on an input when the input is one of its arguments or one
  of them depends on it. For each input the tactic counts the gates and
  constraints that depend on it. The 6 + l inputs with the most are the
  block's inputs. The others are the outer inputs, numbered from 0 from the
  one with the fewest.
- Block b has outer input c at bit c of the Gray code of b, b xor b/2. So
  one outer input changes from each block to the next: input c at one block
  in 2^(c+1).
- Going to the next block evaluates only the gates that depend on that
  input. The constraints are grouped by the lowest-numbered outer input
  they depend on, with a mask of passing patterns for each group, and the
  groups above the input that changed are left as they are.
- The blocks are taken in chunks of 1,024. A thread takes a chunk, sets
  every outer input and evaluates every gate at its first block. With
  several threads the chunks are shorter where there are few blocks, 16 or
  more for each thread.
- Each outer input that changes inside a chunk, ten of them in a chunk of
  1,024, has its own copy of the gates that depend on it, in evaluation
  order, so that a block reads its gates one after the other. Through a
  list of indices into the one array of gates the sweep took 10% to 14%
  more cycles on an efficiency core (`xorshift_r14_85`,
  `fastlec_cep_14_T27_58`, `bwmdm_28_2`). Where the copies would take more
  than 256 MiB the chunks are shorter.
- Nothing changes in the certificate, which lists the inputs in variable
  order and the gates in the orientation's order. The checkers went on
  evaluating every gate under every pattern. Since 2 December the Rust
  checker goes from block to block as well, by a plan of its own (the
  section on the checkers in Rust).

The work limit counts the same way since that day. It is on the word
operations of the sweep as it is made, the gates and constraints evaluated
at each block, and no longer on every gate at every block. It was still
10^12 a thread at a 5000 s time limit. `mdp-36-10-unsat`, 36 inputs, is
7.9e11 by the sweep's count and 1.3e12 by the other, so one thread now
sweeps it. The two `quad_res` circuits of the scored list are 2.5e12 and
5.8e12 and were still left to the engine, until the limit went up on 6
December. The log line of a circuit over the limit gives its count and the
limit.

On `bwmdm_28_2` each of the 32 inputs has between 815 and 1,772 of the
3,049 gates depending on it. The 13 with the most are the block's. A block
then evaluates 846 gates and constraints on average in place of 3,051:
5.67e10 word operations in place of 2.05e11, 27.7%.

Checked with the tactic alone, `tools/prototypes/simab`, on the 52 formulas
whose sweep ended in the run of 29 November
(`doc/competition/main_2026_scored_star_full/sim_block_order.json`):

- All 52 answers are the same. The 30 certificates are the same byte for
  byte: 26 as the run's, and 4 as the earlier sweep's where the XOR stage
  answered in the run.
- The 30 exhausted sweeps cost 9.4e11 word operations in place of 3.5e12,
  26.7%.

| family | sweeps | inputs | share of the word operations |
|---|---|---|---|
| multiplier-circuit-miters | 12 | 28 to 32 | 4.6% to 31.5% |
| datapath-equivalence-checking | 6 | 28 to 33 | 4.9% to 26.6% |
| multiplier-equivalence-checking | 2 | 32 | 20.5% to 27.3% |
| hard-cep | 1 | 28 | 9.4% |
| minimum-disagreement-parity | 2 | 32 to 33 | 56.8% to 66.8% |
| lights-out | 4 | 23 to 24 | 67.5% to 98.9% |
| cryptography, graph-coloring, philips | 3 | 16 to 20 | 38.5% to 51.7% |

- The 22 sweeps that end at a model meet it at another block than before:
  between the first block and 98.5% of the patterns, after 40% on average,
  where the run's stopped after 3% to 96%, 37% on average. A block of
  these circuits costs 30% to 99% of its word operations: 85% to 91% in
  the 11 xor-shifting circuits, where most gates depend on each input. The
  22 sweeps cost 1.0e12 word operations to their models in place of 1.1e12.
- The three circuits over the work limit in that run cost 7.9e11 of 1.3e12
  word operations (`mdp-36-10-unsat`), 2.5e12 of 7.3e12 and 5.8e12 of
  1.7e13 (the two `quad_res`).

##### Timed on the performance cores

The old sweep is that of 29 November: every gate at every block, in blocks
of at most 1 MiB. The new one goes from block to block with rows of 128
words (the subsection on rows below). Both are the tactic alone,
`tools/prototypes/simab`. The figures are the CPU seconds and the cycles of
the whole process, reading the formula included.

Ten sweeps at a time, as in the full runs (`sweeps.py run old 10` and
`run new 10`):

| family | sweeps | inputs | share of the word operations | CPU s, old | CPU s, new | cycles, old over new |
|---|---|---|---|---|---|---|
| multiplier-circuit-miters | 12 | 28 to 32 | 4.6% to 31.5% | 755.1 | 148.2 | 4.3 to 19.9 |
| datapath-equivalence-checking | 6 | 28 to 33 | 4.9% to 26.6% | 310.9 | 49.7 | 5.2 to 15.8 |
| multiplier-equivalence-checking | 2 | 32 | 20.5% to 27.3% | 141.5 | 24.0 | 5.2 to 6.6 |
| hard-cep | 1 | 28 | 9.4% | 1.4 | 0.1 | 10.8 |
| minimum-disagreement-parity | 2 | 32 to 33 | 56.8% to 66.8% | 74.2 | 46.9 | 1.4 to 1.5 |
| lights-out | 4 | 23 to 24 | 67.5% to 98.9% | 0.7 | 0.6 | 1.0 to 1.8 |
| cryptography, graph-coloring, philips | 3 | 16 to 20 | 38.5% to 51.7% | 0.4 | 0.2 | 1.5 to 1.8 |
| all 30 exhausted sweeps | | | 26.7% | 1,284.2 | 269.6 | 4.7 |

- The 19 sweeps that took 20 s or more take 10 to 32 s in place of 24 to
  87 s. Their cycles are 1.4 to 7.0 times fewer, 5.0 times at the median.
- The cycles fall by more than the word operations. The 11 miters of 32
  inputs do 3.2 to 4.1 times fewer word operations in 4.3 to 5.9 times
  fewer cycles. The difference is the longer rows, 128 words in place of
  32.
- The two mdp circuits gain least, 1.4 and 1.5 times: most of their gates
  depend on every input.
- The 22 sweeps that end at a model test 1.1 to 6.7 times the patterns per
  cycle, 1.2 to 1.5 times on the 11 xor-shifting circuits. Where the model
  is met decides the rest. 13 of the 22 take fewer cycles than before, and
  together they take 263 s of CPU in place of 411 s. The longest takes
  46 s (`xorshift_r15_175`, its model after 98.5% of the patterns) in
  place of 68 s (`xorshift_r15_113`, after 95.8%).

The solver itself, in the full run of 30 November on the scored list
(and_i_try 3539a6d, `doc/competition/main_2026_scored_star_full2/`),
against the same run of the day before with the old sweep
(`main_2026_scored_star_full/`): sim takes 236 s on the 30 exhausted
sweeps where it took 1,182 s, and 230 s on the 22 that end at a model
where it took 346 s. The 26 ESIM certificates both runs have are the same
byte for byte, and `mdp-36-10-unsat` is swept and refuted in 258 s. The
report has the tables.

Alone on a performance core (`sweeps.py ab`), the round of fewer cycles of
two; the rounds agree within 1%:

| sweep to its end | inputs | share of the word operations | cycles, old | cycles, new | old over new | CPU s, old | CPU s, new |
|---|---|---|---|---|---|---|---|
| dobdm_14_1 | 28 | 4.6% | 3.71e9 | 2.00e8 | 18.6 | 0.92 | 0.05 |
| sbdp4_65 | 28 | 4.9% | 3.05e9 | 1.92e8 | 15.9 | 0.75 | 0.05 |
| fastlec_cep_14_T27_58 | 28 | 9.4% | 3.96e9 | 3.75e8 | 10.6 | 0.98 | 0.09 |
| sbdp4_61_2 | 28 | 7.3% | 3.10e9 | 3.71e8 | 8.4 | 0.77 | 0.09 |
| sbdp4_136_2 | 33 | 13.8% | 2.81e11 | 4.02e10 | 7.0 | 70.1 | 10.0 |
| 16_16_booth_dadda_origin_and_default_mapped_ultra_bit29 | 32 | 20.5% | 2.03e11 | 3.00e10 | 6.8 | 50.3 | 7.5 |
| bwmdm_28_2 | 32 | 27.7% | 2.29e11 | 4.47e10 | 5.1 | 57.1 | 11.1 |
| factorize-1022117 | 20 | 38.5% | 6.64e7 | 3.47e7 | 1.9 | 0.01 | 0.01 |
| lightsout_sat_23_unbounded_totalizer_corner_0_unsat | 23 | 68.0% | 2.48e8 | 1.46e8 | 1.7 | 0.06 | 0.03 |
| gus-md5-08 | 16 | 51.7% | 1.29e9 | 7.79e8 | 1.7 | 0.30 | 0.17 |
| marijn-philips | 20 | 40.4% | 3.20e7 | 2.02e7 | 1.6 | 0.01 | 0.00 |
| mdp-32-12-unsat | 32 | 66.8% | 7.04e10 | 5.15e10 | 1.4 | 17.5 | 12.8 |
| lightsout_sat_24_unbounded_direct_corner_0_unsat | 24 | 98.9% | 1.14e9 | 1.18e9 | 0.97 | 0.28 | 0.29 |

| sweep cut off after 10 s | inputs | share of the word operations | patterns per cycle, new over old |
|---|---|---|---|
| par32-4 | 32 | 54.0% | 2.11 |
| simon-r22-1 | 32 | 75.4% | 1.65 |
| xorshift_r14_85 | 32 | 88.9% | 1.43 |
| mdp-32-11-sat | 32 | 71.5% | 1.39 |

One sweep takes more cycles than before:
`lightsout_sat_24_unbounded_direct_corner_0_unsat`, 3% more alone in both
rounds and the same with ten at a time. 98.9% of its word operations
remain, its rows were 128 words already, and the lists of gates and the
groups of constraints cost that much. It is a sweep of 0.3 s.

##### Timed on the efficiency cores

Measured on 30 November while the performance cores were busy, at
background priority, before the rows were set to 128 words: the new sweep
here has blocks of at most 1 MiB, as the old one (`sweeps.py ab`). The
figure is the cycles of the whole process, reading the formula included,
in the round of fewest cycles of two or three. Cycles and not seconds,
because at background priority an efficiency core runs at one of two clock
rates 2.5 times apart; the rounds agree within 5%, and within 15% on
`marijn-philips`.

| sweep to its end | inputs | share of the word operations | cycles, every gate at every block | cycles, from block to block | ratio |
|---|---|---|---|---|---|
| dobdm_14_1 | 28 | 4.6% | 6.91e9 | 4.06e8 | 17.0 |
| sbdp4_65 | 28 | 4.9% | 5.75e9 | 3.75e8 | 15.3 |
| fastlec_cep_14_T27_58 | 28 | 9.4% | 7.18e9 | 8.14e8 | 8.8 |
| sbdp4_61_2 | 28 | 7.3% | 5.52e9 | 6.73e8 | 8.2 |
| sbdp4_136_2 | 33 | 13.8% | 5.36e11 | 7.94e10 | 6.7 |
| 16_16_booth_dadda_origin_and_default_mapped_ultra_bit29 | 32 | 20.5% | 3.94e11 | 8.42e10 | 4.7 |
| bwmdm_28_2 | 32 | 27.7% | 4.41e11 | 1.24e11 | 3.5 |
| factorize-1022117 | 20 | 38.3% | 1.20e8 | 6.84e7 | 1.8 |
| marijn-philips | 20 | 40.2% | 6.04e7 | 3.78e7 | 1.6 |
| lightsout_sat_23_unbounded_totalizer_corner_0_unsat | 23 | 68.0% | 4.95e8 | 3.53e8 | 1.4 |
| mdp-32-12-unsat | 32 | 66.8% | 1.25e11 | 9.02e10 | 1.4 |
| gus-md5-08 | 16 | 50.2% | 2.33e9 | 1.89e9 | 1.2 |
| lightsout_sat_24_unbounded_direct_corner_0_unsat | 24 | 98.9% | 2.02e9 | 1.80e9 | 1.1 |

| sweep cut off after 40 s | inputs | share of the word operations | patterns per cycle, new over old |
|---|---|---|---|
| par32-4 | 32 | 54.0% | 2.12 |
| simon-r22-1 | 32 | 75.4% | 1.35 |
| mdp-32-11-sat | 32 | 71.5% | 1.33 |
| xorshift_r14_85 | 32 | 88.9% | 1.12 |

No sweep measured takes more cycles than before. With blocks of up to
2 MiB and 4 MiB in place of 1 MiB, one run each on the same cores, the
sweep took 22% and 31% fewer cycles on `bwmdm_28_2` (64 and 128 words a
row in place of 32), 9% and 13% fewer on `sbdp4_136_2`, 7% and 11% fewer
on `mdp-32-12-unsat`, and tested 23% and 39% more patterns a cycle on
`xorshift_r14_85`.

#### Rows of 128 words

A row is a variable's words on the patterns of a block. Until 30 November
a block was sized to take at most 1 MiB for all variables: 32 words a row
for a circuit of 3,000 variables. A gate's loop costs something to start
and something for each word, so longer rows cost less per word, as long as
the rows stay in the cache.

Measured on the performance cores with the row length as a parameter
(`sweeps.py rows`, `SIMAB_ROW`): the word operations per cycle of the
sweep alone. Its cycles are the process's less those of a run stopped at
its first block. Four sweeps go to their end; the two that end at a model
are cut off after 4 s. The figure is the better of two rounds, and for ten
at a time the mean of the ten.

| one sweep at a time | variables | 32 words | 64 | 128 | 256 | 512 |
|---|---|---|---|---|---|---|
| bwmdm_28_2 | 3,082 | 0.876 | 1.153 | 1.269 | 1.277 | 1.161 |
| 16_16_booth_dadda_origin_and_default_mapped_ultra_bit29 | 2,777 | 0.887 | 1.149 | 1.261 | 1.274 | 1.242 |
| sbdp4_136_2 | 1,757 | 0.648 | 0.755 | 0.798 | 0.796 | 0.723 |
| mdp-32-12-unsat | 985 | 0.708 | 0.801 | 0.834 | 0.831 | 0.808 |
| xorshift_r15_113 | 2,965 | 0.996 | 1.221 | 1.238 | 1.175 | 1.076 |
| simon-r22-1 | 3,648 | 0.994 | 1.108 | 1.220 | 1.191 | 1.010 |

| ten sweeps at a time | variables | 32 words | 64 | 128 | 256 | 512 |
|---|---|---|---|---|---|---|
| bwmdm_28_2 | 3,082 | 0.869 | 1.142 | 1.226 | 1.084 | 0.651 |
| 16_16_booth_dadda_origin_and_default_mapped_ultra_bit29 | 2,777 | 0.882 | 1.142 | 1.240 | 1.192 | 0.976 |
| sbdp4_136_2 | 1,757 | 0.641 | 0.751 | 0.795 | 0.781 | 0.642 |
| mdp-32-12-unsat | 985 | 0.707 | 0.798 | 0.828 | 0.825 | 0.777 |
| xorshift_r15_113 | 2,965 | 0.982 | 1.211 | 1.169 | 0.736 | 0.393 |
| simon-r22-1 | 3,648 | 0.958 | 1.086 | 1.100 | 0.583 | 0.335 |

- Rows of 128 words do the most or within 4% of it in all twelve lines.
  Against 32 words they do 1.15 to 1.45 times as much.
- Alone, 256 words are within 5% of 128 either way, and 512 lose 2% to
  17%.
- Ten at a time, longer rows lose where the blocks no longer fit the
  second-level cache, 16 MB for each five cores. A block of 256-word rows
  for 3,000 variables is 6 MB and ten of them are 60 MB. The four circuits
  of 2,700 variables or more then do 4% to 47% fewer word operations a
  cycle than at 128 words, and the two smaller ones 2% fewer or less.

A circuit of many variables needs shorter rows for the same reason.
`mp1-klieber2017s-0490-024-t12` has 30,503 variables and 24 inputs, and
its sweep ends at a model:

| mp1-klieber2017s-0490-024-t12 | 8 words | 16 | 32 | 64 | 128 |
|---|---|---|---|---|---|
| the block | 2 MB | 4 MB | 8 MB | 16 MB | 31 MB |
| one sweep at a time | 0.395 | 0.562 | 0.943 | 1.166 | 1.154 |
| ten at a time | 0.382 | 0.496 | 0.500 | 0.288 | 0.254 |

Under 32 words a row the cost of starting each gate's loop is most of the
sweep, whatever the block takes.

The rule the tactic follows: rows of 128 words; halved to 64 and to 32
while a block is over 4 MiB, and no further; fewer where the circuit has
fewer than 13 inputs. So a circuit of up to 4,096 variables has rows of 128
words, one of up to 8,192 has 64, and a larger one 32.
`SimOptions::row_log2` and `block_bytes` hold the two numbers. No
efficiency-core measurement was made of the final rule; the trial above,
with rows of 64 and 128 words, is the nearest.

#### The compiler's loops against NEON written by hand

`tools/prototypes/simbench` evaluates the gates of an ESIM certificate
with the loop over a row in several forms, every gate at every block, and
prints word operations per second. On a performance core
(`forms_pcores_2026-11-30.log`, `forms_neon8_pcores_2026-11-30.log`; each
form's least CPU time of 25 interleaved rounds):

- `solver`: the loops of `sim.rs`, which the compiler vectorizes.
- `neon`: NEON intrinsics, two words an instruction, with AND/OR gates
  decoded to one operation and table gates evaluated by bit selection.
- `neon8`: the same with eight words an iteration, the loads before the
  stores.

| words a row | `neon` over `solver`: bwmdm_28_2, mdp-32-12-unsat, sbdp4_136_2 | `neon8` over `solver`, the same three |
|---|---|---|
| 2 | 1.66, 1.89, 1.90 | |
| 4 | 1.85, 1.98, 2.19 | |
| 8 | 1.77, 2.06, 1.91 | |
| 16 | 1.37, 1.43, 1.16 | 1.75, 1.82, 1.55 |
| 32 | 1.01, 1.05, 1.07 | 1.20, 1.22, 1.23 |
| 64 | 0.92, 1.06, 1.06 | 1.10, 1.18, 1.21 |
| 128 | 0.93, 1.05, 1.10 | 1.06, 1.15, 1.25 |
| 256 | 0.93, 1.08, 1.12 | 1.06, 1.18, 1.27 |

The first column of ratios is from the first log and the second from the
second, where `neon` over `solver` is 0.92, 1.04 and 1.10 at 128 words.

- The compiler's loops do 0.6 to 0.8e9 word operations a second at 2
  words a row and 3.5 to 5.5e9 at 128. Most of what explicit NEON gains at
  short rows is the start of each loop, and the sweep no longer has short
  rows.
- At 128 words, the row the sweep now uses, the plain NEON loop is 8%
  slower to 10% faster. The loop of eight words is 6%, 15% and 25% faster:
  least on the multiplier miter, which is XOR and AND/OR gates, and most
  on the two circuits with table gates.
- This is the loop alone, on the old order of evaluation.

The same loop inside the sweep as it is now, from block to block with rows
of 128 words: `tools/prototypes/simab/neon_trial.patch` changes
`eval_step` of `sim.rs` to the `neon8` form, and `sweeps.py bins` times a
build of it against the solver's (the feature `trial` of simab's
`Cargo.toml`). Word operations per cycle of the sweep, the better of two
rounds, on performance cores while one other core ran a certificate check:

| sweep | the compiler's loops, one at a time | NEON | ratio | the compiler's loops, nine at a time | NEON | ratio |
|---|---|---|---|---|---|---|
| bwmdm_28_2 | 1.271 | 1.367 | 1.08 | 1.234 | 1.342 | 1.09 |
| 16_16_booth_dadda_origin_and_default_mapped_ultra_bit29 | 1.261 | 1.381 | 1.09 | 1.245 | 1.368 | 1.10 |
| sbdp4_136_2 | 0.800 | 1.001 | 1.25 | 0.797 | 0.991 | 1.24 |
| mdp-32-12-unsat | 0.835 | 1.017 | 1.22 | 0.830 | 0.997 | 1.20 |
| xorshift_r15_113, cut off after 4 s | 1.239 | 1.334 | 1.08 | 1.185 | 1.285 | 1.08 |
| simon-r22-1, cut off after 4 s | 1.224 | 1.236 | 1.01 | 1.140 | 1.164 | 1.02 |

- The sweep gains what the loop alone gains: 8% to 10% on the multiplier
  circuits and on xor-shifting, 20% to 25% on the two circuits with table
  gates,
  1% to 2% on `simon-r22-1`.
- The trial gives the same answers, the same counts of word operations and
  patterns, and byte for byte the same certificates as the solver's sweep
  on the eight formulas tried, and the tactic's unit tests pass on it.
- It is not in the solver. The sweep's loops are the compiler's, in safe
  Rust for every architecture. The trial is `unsafe` code for one
  architecture, with the present loops kept for the others and for rows
  under eight words.

##### Tests

The unit tests compare every signal of a block with a scalar evaluation of
the circuit under each pattern, and a sweep that goes from block to block
with one that starts afresh at each block, on random circuits. A formula
with one model, or none, is swept with rows of 16, 32, 64 and 128 words,
and with a work limit at, above and just below its count. 17 faults put
into the sweep, the row rule and the work limit one at a time each fail at
least one test, in a debug and in a release build.

#### The sweep on the GPU

Since 6 December `--sim-gpu` makes the sweep on the Mac's GPU, with
Apple's Metal, in place of the CPU threads. The flag is off by default,
and the CPU sweep is unchanged. The SAT Competition has no GPUs, so the
flag is for runs on this machine. The code is in
`src/hydra_star/sim_gpu.rs`.

- A GPU thread takes one word of patterns. A few inputs take their
  patterns inside the word, and the bits of the word's number give the
  others. The inputs are in the order of the CPU sweep's plan.
- The words are in plain binary order, not in Gray code. So every thread
  evaluates every gate and constraint on its word, and the GPU's work is
  `full_work`, not the work of the sweep from block to block.
- A pattern that passes goes back to the CPU. The CPU evaluates the
  circuit on it again, and the solver checks the model against every
  clause, as after a CPU sweep.
- When no pattern passes, the solver writes the same ESIM certificate as
  after a CPU sweep: the certificate does not depend on the sweep. The two
  checkers are unchanged and run on the CPU.
- Every command buffer must complete without an error, and every
  threadgroup counts itself. A sweep that dispatched fewer words, or
  counted fewer threadgroups, than its patterns need is an error, not an
  exhaustion. After an error the CPU sweeps, within the CPU's work limit.
- The code calls the Objective-C runtime from Rust (`objc_msgSend`), so
  the package has no new dependency. On other systems `--sim-gpu` logs
  that there is no GPU sweep, and the CPU sweeps.

##### Two kernels

The plan was to try a simple kernel first, then a kernel for each circuit.

- The interpreted kernel is one program for every circuit. It reads the
  gates and constraints from buffers and keeps every signal's value in
  device memory, a row for each signal. The threads of a SIMD group read
  consecutive words. A word is 64 patterns.
- The compiled kernel is Metal source that the solver generates for the
  circuit and compiles when the sweep starts. Each gate is a line of code
  and each signal a local variable, so the values stay in registers. A
  word is 32 patterns: the GPU's registers and integer operations are 32
  bits wide.

The traffic to device memory limits the interpreted kernel. On the seven
refutations below it sweeps at 0.6 to 2.4 times the speed of one CPU
thread. There the compiled kernel's sweep is 46 to 95 times faster than
the interpreted kernel's, 81 times at the median. `--sim-gpu` uses the
compiled kernel. The interpreted kernel stays as the first version and as
a second evaluation in the tests.

In the compiled kernel the constraints come first. Each constraint comes
right after the gates it reads, the constraints with the fewest gates
first. A SIMD group stops after a constraint when none of its patterns
passes, if a tenth of the gates or more remain. Against the plan's order
with no stop, in a trial build (two rounds each, which agree within 3% on
the sweeps of 0.1 s or more):

| sweep | GPU s, the plan's order | GPU s, constraints first | ratio |
|---|---|---|---|
| quad_res_r30_m35 | 20.9 | 7.9 | 2.7 |
| mdp-36-10-unsat | 6.61 | 2.34 | 2.8 |
| simon-r20-0 | 0.200 | 0.174 | 1.15 |
| bwmdm_28_2 | 0.166 | 0.150 | 1.1 |
| mdp-32-14-unsat, mdp-32-12-unsat, par32-4 | 0.026 to 0.126 | 0.024 to 0.128 | 0.9 to 1.1 |
| xorshift_r15_175 | 0.078 | 0.458 | 0.17 |

The stops alone, in the plan's order, took `quad_res_r30_m35` to 7.1 s
and did not help `mdp-36-10-unsat`. On `xorshift_r15_175` both forms are
slower, 6 to 10 times. Its 32 constraints are the output bits, and a
group's patterns fail them only near the end. It loses 0.4 s of wall time
there, where `mdp-36-10-unsat` gains 4.3 s and `quad_res_r30_m35` 13 s.

##### Which sweeps go to the GPU

- The GPU's work limit is on `full_work`, in words of 64 patterns:
  `SimOptions::max_gpu_work`. The solver sets it to 2e10 for each second
  of the time limit, at most 1e14. The CPU's limit is unchanged. A circuit
  over the CPU's limit and under the GPU's is swept on the GPU only.
- A sweep that the CPU's threads make before the GPU starts stays on the
  CPU. The CPU's time is estimated from the sweep's work at 4e9 word
  operations a second a thread. The GPU's start is estimated at 0.05 s and 0.15 ms a
  gate or constraint, to generate and compile the kernel. The note in the
  log line says which side swept and why.
- The kernel's generation and compile take 0.22 to 0.42 s on the
  circuits of 950 to 3,300 gates in the table below, 1.05 and 1.27 s on
  the `quad_res` circuits of 6,473 and 7,490 gates, 2.7 s on 30,478 gates
  (`mp1-klieber2017s-0490-024-t12`) and 10.8 s on 69,381
  (`gus-md5-08`). One thread sweeps those last two in 0.23 s and 0.18 s.
- macOS keeps compiled kernels in a cache of its own. It keys on the
  compiled code, not only on the source text. A second sweep of a circuit
  compiles its kernel in 0.001 to 0.05 s (0.2 s for `gus-md5-08`). The
  times below are of a first compile, as in the competition, where every
  instance is new. For that, `HYDRA_SIM_GPU_SALT` puts a hash of its value
  into the kernel as a constant, and each timed run had a value of its own.

##### Timed on the scored list

The sim tactic alone (`tools/prototypes/simab`, with `SIMAB_GPU=compiled`
for the GPU), on the six slowest refutations of the full run of
30 November, `sbdp4_136_2`, five satisfiable circuits and the two
`quad_res` circuits. The figure is the tactic's wall time: recognition,
plan, sweep and certificate, without reading the formula. It is the
median of three rounds, which interleave the CPU runs; the GPU rounds
came after them. The rounds agree within 5%, and within 16% for
`mdp-36-10-unsat` on ten threads. The two `quad_res` circuits had one
round on the CPU: their figures on ten threads are one run each, and on
one thread the work limit of that day refused the sweep ("over the
limit"; since 6 December one thread sweeps them, the section on the work
limit below). Their GPU figures are medians of three rounds, as for the
others. Apple M4 Pro: ten performance cores, a
GPU of 20 cores. Load average 3 to 12 during the runs, mostly the runs
themselves; macOS's `mediaanalysisd` and XProtect took about 2.5 cores
during the GPU rounds.

The GPU figure includes the GPU's start: 0.03 to 0.04 s to open the Metal
device, then the kernel's generation and first compile. "Kernel" is the
generation and the compile only. "On the GPU" is the command buffers' time
on the GPU. "Cached kernel" is one run immediately after the circuit's third
GPU run, with the same salt, so macOS gives the compiled kernel from its
cache. The two ratios use the GPU figure with the first compile. The
script, the records of every run and the checker's log are in
`tools/prototypes/simab/gpu_2026-12-06/`; `table.py` there makes this table
from the records.

| sweep | inputs | answer | CPU s, 1 thread | CPU s, 10 threads | GPU s | of which kernel | of which on the GPU | GPU s, cached kernel | 1 thread over GPU | 10 threads over GPU |
|---|---|---|---|---|---|---|---|---|---|---|
| mdp-36-10-unsat | 36 | UNSAT | 242 | 31.2 | 2.71 | 0.29 | 2.34 | 2.42 | 89 | 11.5 |
| mdp-32-14-unsat | 33 | UNSAT | 24.0 | 2.97 | 0.42 | 0.23 | 0.13 | 0.18 | 58 | 7.1 |
| mdp-32-12-unsat | 32 | UNSAT | 12.9 | 1.60 | 0.35 | 0.23 | 0.07 | 0.11 | 36 | 4.5 |
| bwodm_28_5 | 32 | UNSAT | 11.1 | 1.35 | 0.52 | 0.33 | 0.15 | 0.18 | 21 | 2.6 |
| bwmdm_28_2 | 32 | UNSAT | 11.1 | 1.37 | 0.54 | 0.35 | 0.15 | 0.18 | 21 | 2.6 |
| bdmdm_28_1 | 32 | UNSAT | 12.6 | 1.59 | 0.54 | 0.35 | 0.16 | 0.18 | 23 | 2.9 |
| sbdp4_136_2 | 33 | UNSAT | 10.0 | 1.17 | 0.54 | 0.28 | 0.22 | 0.25 | 18 | 2.2 |
| xorshift_r15_175 | 32 | SAT | 35.4 | 4.50 | 0.92 | 0.42 | 0.46 | 0.49 | 39 | 4.9 |
| xorshift_r15_113 | 32 | SAT | 31.2 | 4.10 | 1.07 | 0.42 | 0.61 | 0.64 | 29 | 3.8 |
| simon-r20-0 | 32 | SAT | 25.2 | 3.28 | 0.49 | 0.28 | 0.17 | 0.20 | 52 | 6.7 |
| mdp-32-11-sat | 32 | SAT | 5.87 | 0.76 | 0.34 | 0.24 | 0.04 | 0.10 | 17 | 2.3 |
| par32-4 | 32 | SAT | 7.01 | 0.85 | 0.39 | 0.32 | 0.03 | 0.06 | 18 | 2.2 |
| quad_res_r30_m35 | 36 | UNSAT | over the limit | 165 | 9.02 | 1.05 | 7.89 | 7.99 | | 18.3 |
| quad_res_r33_m36 | 37 | UNSAT | over the limit | 346 | 38.6 | 1.27 | 37.2 | 37.3 | | 9.0 |

- The answers agree. Each refutation's certificates are the same byte
  for byte: 11 for each of the seven (three rounds of each configuration,
  one cached GPU run and one run of the interpreted kernel) and 5 for each
  `quad_res` circuit (one CPU run, four GPU runs). The models were checked
  against every clause.
- A refutation of 32 or 33 inputs takes 0.35 to 0.54 s on the GPU, 18
  to 58 times less than on one thread and 2.2 to 7.1 times less than on
  ten. The kernel is 52% to 65% of that time. With the kernel cached, it
  takes 0.11 to 0.25 s.
- The longer the sweep, the larger the gain. `mdp-36-10-unsat` takes
  2.7 s in place of 242 s on one thread and 31 s on ten.
- A satisfiable circuit's time depends on where its model is in the order
  of the sweep. The GPU met the five models after 28% to 78% of the
  patterns, the CPU after 19% to 99%.
- For three small sweeps the CPU is faster than the GPU with a first
  compile, and the rule above keeps them there:
  `lightsout_sat_24_unbounded_direct_corner_0_unsat` 0.29 s on one thread
  against 0.39 s, `mp1-klieber2017s-0490-024-t12` 0.23 s against 2.8 s,
  `gus-md5-08` 0.18 s against 11.0 s. With the kernel cached, the GPU takes
  0.05 s, 0.08 s and 0.43 s, so it is faster on the first two. The rule
  always estimates a first compile, as for a new instance.

##### The two quad_res circuits

`quad_res_r30_m35` and `quad_res_r33_m36`, prime testing, were over the
CPU's work limit on one thread until 6 December (2.5e12 and 5.8e12 word
operations; the section on the work limit below). The index of the scored
list records their status as unknown. In the full run of 30 November both
solvers ran out of the 5,000 s on them, and so did all 33 entrants of 2026
(`sat_benchmarks/sc_results/2026/scores.csv`: `solver-timeout` for each).
Ten CPU threads sweep them in 165 s and 346 s, the GPU in 9.0 s and
38.6 s: no input pattern passes, so both are unsatisfiable. They have 36
and 37 inputs, 6,473 and 7,490 gates (about a quarter of them table
gates) and 289 and 304 test clauses.

The Rust checker verified with Verus (`esim_check_rs --threads 0`, built
from `verus/` at 64c8805) accepts both certificates, `s VERIFIED UNSAT`.
It takes 134 s and 303 s on the 14 cores, 1,739 s and 3,931 s of CPU:
1.06 and 1.14 times the CPU of the sweep on ten threads (1,645 s and
3,448 s). The Lean checker accepts them too, in 2,886 s and 7,165 s on
the 14 cores (the section on the work limit below). These answers count
only if ESIM and its checkers are admitted, as for the other sim
refutations.

##### Tests

`the_gpu_kernels_pass_the_patterns_that_pass` runs 32 random circuits of
0 to 12 inputs through both kernels, in one dispatch and in dispatches of
4 words. It compares every pattern's result with a scalar evaluation and
checks that each input pattern is at one place. It also runs the sweep
that stops at the first pattern that passes.
`the_gpu_sweep_finds_the_model_or_gives_the_cpus_certificate` runs `solve`
with each kernel on the planted formula of 18 inputs. The GPU finds the
one model wherever it is, and with no model it gives the CPU's
certificate byte for byte. `a_small_sweep_stays_on_the_cpu` tests the
rule. 19 faults put into the GPU module one at a time each fail at least
one of the first two tests. Examples are a wrong input word, a table read
in the wrong order, a lost negation, a wrong pattern number, a last
dispatch left out, a stop when one thread of a group fails, and a gate
before the gates it reads.

##### Recommendation

- Keep `--sim-gpu` as an opt-in for runs on this Mac: scans of benchmark
  lists, and long sweeps. It takes `mdp-36-10-unsat` from 242 s on one
  thread, or 31 s on ten, to 2.7 s. The two `quad_res` circuits, over the
  CPU's work limit when this was written, take 9.0 s and 38.6 s on the GPU;
  since the limit went up, one thread sweeps them in 1,225 s and 2,733 s
  (the section on the work limit below).
- Keep the CPU sweep on one thread as the default. The competition has no
  GPU and counts CPU time.
- The checkers stay on the CPU, so a GPU sweep does not make a check
  faster. The Rust checker on one thread takes about as long as the CPU
  sweep on one thread, and many times as long as the GPU sweep.
- Not done, and the next steps if the flag is used: compile the kernel
  while the CPU starts the sweep, since the compile is most of the GPU's
  time on 32-input circuits; a cost for each kind of gate in the GPU's
  work limit, since a table gate costs several times an XOR there; and a
  decision on the interpreted kernel, which only the tests use.

#### The work limit since 6 December

Until 6 December a sweep on the CPU could cost 2e8 word operations for
each second of the time limit, at most 10^12 a thread: at 5,000 s that is
3 to 7 minutes on a performance core, 4% to 8% of the time limit. In the
run of 30 November it left two circuits of at most 40 inputs to the
engine, the two `quad_res` ones (2.5e12 and 5.8e12 word operations), and
neither satsuma nor any of the 33 entrants of 2026 solved them.

Now the limit is 1.25e9 word operations a thread for each second of the
time limit (`sim::WORK_PER_SECOND`, `sim::default_max_work`): 6.25e12 at
5,000 s, and 6.25e12 where there is no time limit. 1.25e9 is half the
slowest rate of the complete sweeps of the run of 30 November, 2.5e9 a
second with ten jobs at a time on performance cores. So there a sweep at
the limit takes half the time limit, and on a machine two times slower it
still ends in time. The deadline ends a sweep 5 s before the time limit in
any case. `--sim-max-work W` sets the limit; `--sim-threads` multiplies the
default.

On the scored list nothing else changes. Every other circuit that sim
swept in that run was under the old limit, and the other circuits it read
have 50 inputs or more, which the input limit rejects first.

Timed with the stage as `duo.py` starts it (`sat -b hydra_star_satsuma -t
5000 --proof F --no-verify --stop-at-fallthrough`), the build of this
change (sha256 b07884c2…), one thread each, the two at a time on
performance cores with nothing else heavy running. The logs and
`results.jsonl`, in the format of `duo.py`'s, are in
`doc/competition/quad_res_work_limit_2026-12-06/`; the certificates are in
`sat_benchmarks/runs/quad_res_work_limit_2026-12-06/`.

| instance | inputs | gates | word operations | of the limit | solve | word operations a second |
|---|---|---|---|---|---|---|
| `quad_res_r30_m35` | 36 | 6,473 | 2.48e12 | 40% | 1,225 s | 2.02e9 |
| `quad_res_r33_m36` | 37 | 7,490 | 5.79e12 | 93% | 2,733 s | 2.12e9 |

- Both answer UNSAT, `prover=sim`, `proof-format=esim`. Each certificate is
  byte for byte that of the GPU sweeps and the sweep on ten threads above,
  which the Rust checker accepts.
- The Lean checker accepts both certificates, `s VERIFIED UNSAT`. It is
  the build of commit 706ced9 that checked the 27 certificates of the run
  on 2 December (`proof/.lake/build/bin/esim_check`, sha256 abce031e…).
  It ran on the night of 6 to 7 December, one check at a time, with its 64
  tasks on the 14 cores. Each formula is the benchmark's file, the same
  bytes as the file the solve read.

  | instance | Lean: wall | processor time | peak memory | Rust, 14 threads: wall |
  |---|---|---|---|---|
  | `quad_res_r30_m35` | 2,886 s | 37,853 s | 149 MiB | 134 s |
  | `quad_res_r33_m36` | 7,165 s | 94,101 s | 170 MiB | 303 s |

  The Lean times are 5.4 and 13.4 times its 533 s on `mdp-36-10-unsat`,
  and the gates times the patterns are 5.3 and 12.3 times as many: the
  Lean checker evaluates every gate at every block. They are 22 and 24
  times the Rust checker's. The three busiest other processes were sampled
  every 60 s: in all 166 samples they used less than one core together,
  0.82 at most and 0.06 at the median. Records: `lean_check.jsonl` (the
  checker's line, then one line a check) and `lean_load.jsonl` in the same
  folder, with the checker's two outputs.
- These two sweep at 2.0e9 and 2.1e9 word operations a second, below the
  2.5e9 that sets the limit. About a quarter of their gates are table
  gates, and a table gate costs more than one operation a word. So
  `quad_res_r33_m36`, at 93% of the limit, takes 55% of the time limit.
- The run of 30 November with these two answers in place of the two time
  outs: 323 solved in place of 321, PAR-2 2252.2 in place of 2292.3
  (`doc/hydra_star_satsuma_solver_figures.py`). Under the 2026 rules
  nothing changes: ESIM is refused, and the engine still runs out of time
  after the sweep.

## Results on the scored 2026 list

Tactics only, `tools/gbd/star_scan.py`, the development build, four
efficiency cores of the Apple M4 Pro at background priority while its
performance cores ran the paired comparison. Every model was rechecked
against the file outside the solver. The index records a status for 8 of the
31 decided instances, and the verdicts agree with all 8.

| family | instances | decided | by | time | the 2026 winner |
|---|---|---|---|---|---|
| linear-equations | 12 | 12 SAT | linmod | 0.07 to 0.19 s | 0 solved |
| xor-shifting | 11 | 11 SAT | sim, 32 inputs, 4 threads | 5 to 36 s | 0 solved |
| minimal-disagreement-parity | 2 | 2 SAT | sim, 32 inputs: par32-4-c, and par32-4 after 791 constants | 6 s and 40 s | 0 solved |
| binary-tree-parity | 1 | 1 SAT | xor | 0.01 s | 0 solved |
| lights-out | 7 | 3 SAT, 4 UNSAT | xor, one by sim | 0.004 to 0.63 s | 5 solved |
| minimum-disagreement-parity | 4 | 1 SAT, 3 UNSAT | sim with table gates, 32 to 36 inputs | 25 to 1,133 s | 0 solved; no checked answer from any entrant on the three UNSAT |

All four lights-out UNSAT answers carry a proof that VeriPB verifies.

Two of these came from reading more structure.

- `par32-4` is its compressed twin plus 791 constants and 1,052 variable
  aliases. As written it has 89 undefined variables; with the constants
  substituted into the gates it has 32.
- `two-trees-1023v` is 1,022 XORs on 1,023 variables, 165 of them with one
  clause replaced by a shorter clause that subsumes it. The XOR stage now
  recovers those, and where every variable lies in the XOR system and the
  system leaves at most 2^20 solutions it tries them against every clause.
  The XORs form cycles, so the sim tactic's peeling leaves 88 inputs; the
  elimination leaves almost none.

### Parity with noise: the mdp instances

The four minimum-disagreement-parity instances ask for a 32- or 36-bit
secret that disagrees with at most k of a list of noisy parity equations.
Each is a circuit: the disagreement of each equation is an XOR on four
variables, and a counter of the disagreements is made of table gates and
AND/OR gates, with a unit clause on its last output. The sim tactic reads 32 to 36
inputs. In 2026 only LymphoSAT solved `mdp-32-11-sat`. No entrant gave a
checked answer on the three unsatisfiable ones: the experimental-track
kissat-sup answered `mdp-32-12-unsat` in 936 s and `mdp-32-14-unsat` in
1,722 s without a proof, and no entrant answered `mdp-36-10-unsat`. All
three certificates below were verified by the Lean checker.

| instance | inputs | gates: XOR, AND/OR, table | sim, 4 threads | certificate | `esim_check` |
|---|---|---|---|---|---|
| mdp-32-11-sat | 32 | 503 XOR, 63 AND/OR, 440 table | SAT, 25 s, model checked | | |
| mdp-32-12-unsat | 32 | 498 XOR, 63 AND/OR, 392 table | UNSAT, 52 s | 47 KB | 668 s on one efficiency core |
| mdp-32-14-unsat | 33 | 491 XOR, 63 AND/OR, 392 table | UNSAT, 104 s | 46 KB | 1,156 s on one efficiency core |
| mdp-36-10-unsat | 36 | 638 XOR, 71 AND/OR, 505 table | UNSAT, 1,133 s | 61 KB | 4,804 s in parallel on the efficiency cores, 11,550 s of CPU |

Those times are from the scan of 28 November, on four efficiency-core
threads with every gate at every block. In the run of 30 November, on one
thread of a performance core with ten jobs at a time and the sweep from
block to block, `mdp-32-11-sat` takes 6.2 s, `mdp-32-12-unsat` 15.1 s,
`mdp-32-14-unsat` 28.9 s and `mdp-36-10-unsat` 258.3 s
(`doc/hydra_star_satsuma_solver.pdf`). All 77 stage answers of that run
are verified by every checker for their format. The checks of
`mdp-36-10-unsat` took 752 s for the Lean checker on all cores and 1,676 s
for the Rust one on one core, which had the core to itself for most of
that. Checked again alone on 2 December, with the Rust checker of that
day, the same certificate took the Lean checker 566 s, the Rust checker
653 s on one thread and 72 s on 14 threads (below, with the checkers).

### Equivalence checking: UNSAT by exhaustion

The 2026 list has 19 instances that compare two arithmetic circuits:
multiplier-circuit-miters 12, datapath-equivalence-checking 6, hard-cep 1.
All are unsatisfiable. The winner solved 15, in 3,628 to 4,918 s, and timed
out on 4.

With gates of up to three inputs the sim tactic reads 15 of them as
circuits with 28 to 34 inputs and finds that no input pattern passes, in 1
to 158 s on four efficiency-core threads. Every one of the 15 certificates
was verified by the Lean checker, on one thread, in 6 to 484 s.

| instance | inputs | the 2026 winner | fastest verified entrant (how many) | kissat-sup, no proof | sim | certificate | `esim_check` |
|---|---|---|---|---|---|---|---|
| bdmbwm_28_94 | 32 | 3,857 s | 1,302 s (12) | 2,510 s | 71 s | 80 KB | 270 s |
| bdmdm_28_1 | 32 | 4,356 s | 1,426 s (11) | 3,238 s | 80 s | 104 KB | 362 s |
| bdoawm_28_4 | 32 | 4,291 s | 1,539 s (10) | 3,027 s | 77 s | 101 KB | 351 s |
| bdobwm_28_54 | 32 | 4,604 s | 1,584 s (8) | 2,661 s | 73 s | 87 KB | 306 s |
| bdodo_28_6 | 32 | 4,918 s | 1,619 s (8) | 2,806 s | 77 s | 95 KB | 308 s |
| bwmdm_28_2 | 32 | 3,635 s | 1,187 s (14) | 3,398 s | 89 s | 105 KB | 359 s |
| bwoadm_28_5 | 32 | timeout | 1,515 s (11) | 3,071 s | 154 s | 100 KB | 351 s |
| bwoawm_28_5 | 32 | 3,970 s | 1,451 s (13) | 3,014 s | 87 s | 101 KB | 357 s |
| bwobdm_28_56 | 32 | 4,715 s | 1,420 s (9) | 2,627 s | 69 s | 85 KB | 298 s |
| bwodm_28_5 | 32 | 4,306 s | 1,348 s (14) | 3,087 s | 83 s | 100 KB | 348 s |
| bwodo_28_7 | 32 | 4,157 s | 1,327 s (13) | 2,855 s | 75 s | 95 KB | 311 s |
| dobdm_14_1 | 28 | 3,628 s | 1,989 s (13) | 108 s | 1 s | 32 KB | 6 s |
| fastlec_cep_14_T27_58 | 34 | timeout | none | 118 s | 158 s | 35 KB | 484 s |
| sbdp4_138 | 32 | timeout | 1,658 s (6) | 2,771 s | 78 s | 94 KB | 329 s |
| sbdp4_65 | 28 | timeout | 2,741 s (7) | 88 s | 2 s | 31 KB | 6 s |

The official results distinguish answers whose proof the organizers
checked. The experimental-track entrant kissat-sup answered without a proof;
the column "fastest verified entrant" leaves it out. No entrant gave a
checked answer for `fastlec_cep_14_T27_58`.

The other four datapath instances use gates of four inputs, such as
`x = a ∧ majority(b, c, d)`, written with clauses of four and five literals:
table gates on five variables. With those the tactic reads them with 28 to 34
inputs, and they are certified the same way, with gates of four arguments
(`g 4` lines, `g u` in version 1 of the format):

| instance | inputs | gates of four arguments | the 2026 winner | fastest verified entrant (how many) | sim, 2 threads | certificate | `esim_check`, parallel |
|---|---|---|---|---|---|---|---|
| sbdp4_61_2 | 28 | 59 | 4,592 s | 1,902 s (8) | 9 s | 24 KB | 13 s |
| sbdp4_136_2 | 33 | 170 | 4,324 s | 1,772 s (8) | 796 s | 73 KB | 1,149 s |
| sbdp4_138_2 | 33 | 168 | 4,613 s | 1,620 s (11) | 512 s | 73 KB | 626 s |
| sbdp4_140_2 | 33 | 170 | 4,425 s | 1,690 s (12) | 124 s | 73 KB | 465 s |

These ran on efficiency cores shared with other jobs, so their times
vary: the three 33-input instances are nearly the same circuit and took 124
to 796 s. All 19 arithmetic-equivalence instances of the list are now
answered with certificates the Lean checker verified.

These are answers with a certificate in a format the competition does not
accept. They count only if ESIM and its checker are admitted.

## Two recognisers from the anniversary 2022 list

Since 23 December the XOR stage and the Cook prover each recognise one more
structure. Tests on the 1,006 instances that our runs leave undecided showed
that a parity argument or a counting argument refutes 24 of them, and that
neither tactic found the argument. The tests ran on 22 and 23 December with a
prototype in `tools/prototypes/state_sweep/`; that folder is not in the repo.
All 24 are on the anniversary 2022 list; none of the 79 undecided instances
of the scored 2026 list is refuted this way.

### The XOR stage: an XOR that clauses on three variables imply

The 14 `ecgrid` instances are even-colouring formulas: a variable is an edge
of a graph, and at each vertex exactly half of the edges are true. In
`ecgrid` every vertex has four edges, apart from one vertex with two.

- "Exactly two of a, b, c, d" is eight clauses of three literals: for each
  three of the four variables, the clause of the three positive literals
  and the clause of the three negative literals.
- Every assignment that the eight clauses allow has two true variables, so
  the sum a + b + c + d is even: an XOR on four variables. No clause has all
  four variables. The stage looked for the 2^(k-1) clauses of an XOR on one
  set of k variables and recovered none of these.
- Every variable lies at two vertices. The equations of all the vertices
  therefore sum to 0 on the left. On the right they sum to 1, from the
  vertex with two edges, of which exactly one is true.

The stage now also recovers an XOR on four variables where the clauses on
three of them exclude all eight assignments of one parity
(`xor_gauss::implied_xors4`):

- A clause on three of four variables excludes two assignments of the four,
  one of each parity.
- The candidates are the sets of four variables whose four subsets of three
  each carry a clause. The subsets are sorted, and two subsets that share
  their two smallest variables give a candidate when the other two subsets
  are in the list.
- Where more than four subsets share their two smallest variables, none of
  them is tried. On some formulas up to 51 subsets share them and every
  pair fails: `tph20` has 213,200 subsets and 2.0 million pairs, which took
  0.38 s of processor time. With the limit it has 7,300 pairs. "Exactly two
  of four" has two such subsets.
- These XORs join the system only in a formula that is not all XORs, and
  only where the system stays under the stage's limit of 50 million words
  for a formula of that kind. The clauses stay in the formula.

The proof is Gocht and Nordström's construction, unchanged. Its step that
tries the 2^k assignments of an XOR needs, for each assignment of the wrong
parity, a clause of the formula that the assignment makes false. The clause
on three variables is one.

### The Cook prover: a pigeonhole with missing edges

In a pigeonhole formula on a bipartite graph a pigeon has an edge to some of
the holes only. A variable is an edge. A pigeon is the clause of its edges,
and a hole has the clause (not x or not y) for every two of its edges x
and y. The four instances `randomG-n17-d05` to `randomG-n20-d05` are of this
kind, with 18 to 21 pigeons, one hole less, and 4 to 15 edges a pigeon. So
are the 9 `hgen8` instances, with 53 or 65 pigeons of four edges and one
hole less; `hgen8` also negates variables at random.

The prover's embedded-pigeonhole shape needs clauses of one length and, in
every hole, an edge from every pigeon. It did not match. The new shape
(`cook_pbp::detect_graph_pigeonhole`) reads literals, not variables:

- The pigeons are the clauses of three or more literals, taken shortest
  first, each kept if it shares no literal with a pigeon already kept.
- A clause (x or y) excludes the two literals (not x) and (not y). The holes
  are the groups into which such clauses connect the pigeons' literals.
- The shape matches where every two literals of every hole have their
  clause and there are fewer holes than pigeons. A literal in no such
  clause is a hole of its own.
- P pigeons need P true literals, and C holes allow C. With C < P that
  refutes the formula, whatever other clauses it has.

The proof has cutting-planes steps only, so no step depends on a clause
outside the structure. For a hole with literals l_1 to l_s it derives "at
most one is true", the sum of the negated literals at least s - 1, one
literal at a time: k - 2 times the constraint on l_1 to l_(k-1), plus the
k - 1 clauses that exclude l_k and an earlier literal, divided by k - 1 and
rounded up. The sum of the pigeon clauses and of the holes' constraints
then cannot hold.

### The 27 instances of the three families

`doc/competition/recognisers_2026-12-23/targets.py`, every tactic on, a
proof asked for, one instance at a time at utility priority while another
session's run held the performance cores. The list status of all 27 is
UNSAT, and every answer is UNSAT. The run of October is
`hydra_circuit_satsuma` with 5,000 s an instance.

| family | instances | run of October | prover | answer in | proof | VeriPB verifies it in |
|---|---|---|---|---|---|---|
| `ecgrid6x135` to `ecgrid6x250` | 14 | 2 UNSAT in 1,135 s and 3,438 s, 12 undecided | xor, 811 to 1,501 XORs in the refutation | 79 to 248 ms | 1.6 to 3.1 MB | 0.10 to 0.69 s |
| `hgen8` | 9 | 9 undecided | cook, 53 > 52 or 65 > 64 | 0.4 to 3.3 ms | 4.3 to 5.3 KB | 0.01 s or less |
| `randomG-n17-d05` to `randomG-n20-d05` | 4 | 1 UNSAT in 2,507 s, 3 undecided | cook, 18 > 17 to 21 > 20 | 0.3 to 0.5 ms | 6.4 to 9.8 KB | 0.01 s or less |

With these 27 answers at 1 s each, the October run's count on the
anniversary list goes from 4,403 to 4,427 of 5,355, and its PAR-2 from
1,982.7 to 1,936.5. That is computed from the October times, not run.

### The two builds on both lists

`ab.py` in `doc/competition/recognisers_2026-12-23/` compares two builds of
the solver: the build of commit c690460, the last one before the
recognisers, and the build with them. It runs the Cook prover and the XOR
stage of each build on the instances of the two lists. The scored 2026 list
and the anniversary 2022 list have 5,680 instances together. The other
tactics are off, a proof is asked for, and no engine runs. One instance
runs at a time, at utility priority, and the two builds take turns to run
first.

The run took 4 h 20 min on 23 and 24 December. Both builds ran 5,307
instances. The other 373 have more than 5.1 million clauses: the Cook
prover is off above 1 million clauses and the XOR stage above 5 million.

- **Answers.** The old build answers 270 instances, 253 UNSAT and 17 SAT.
  The new build gives the same answer on each, and answers 49 more, all
  UNSAT. No answer of either build contradicts a list status.
- **Proofs of the 49.** VeriPB verifies each (`check.py`).
- **New verdicts: 24 of the 49.** Our full runs leave them undecided: 12
  `ecgrid`, 9 `hgen8` and 3 `randomG`. `gains.py` lists each of the 49 with
  its result in the full runs.
- **No new verdict: 25 of the 49.** A full run decides them already.
  - 3 are among the 27, decided in 1,135 to 3,438 s.
  - 22 are instances that the engine refutes in 0.3 to 0.7 s: 14 FPGA
    routing instances (`homer06` to `homer20`, `aloul-chnl11-13`), 2
    `Pb-chnl` and 6 `chnl-NNNxNNN`. The new shape finds 20 to 202 pigeons
    and 18 to 100 holes in them. Nine of the 22 are on the scored list.
  - For these 22 the prover changes from the engine to the Cook prover.
    With every tactic on, the Cook prover refutes each in 0.6 to 289 ms.
    VeriPB verifies each proof in 1.3 s or less (`targets.py` with the
    records of `ab.py`).
- **More XORs, same answer.** On 10 `fixedbandwidth-eq` instances the new
  build recovers 60 to 81 XORs where the old build recovers none. The
  system of these XORs has a solution, and the stage passes the formula on
  as before.
- **Without a proof asked for.** `ab.py` always asks for a proof. Without
  one the XOR stage also propagates the units that the elimination forces.
  `noproof.py` runs both builds that way on the 59 instances where the
  recognisers take part: the 49, and the 10 with more XORs. Each build
  gives the same answer as with a proof asked for.
- **The answers that both builds give.** `ab.py` keeps only the proofs of
  the 49. The change to the proof writer of the XOR stage is in the path of
  every proof of that stage. `recheck.py` therefore runs each build twice
  more on the 270 instances that both answer.
  - Every run repeats the answer.
  - VeriPB verifies all 506 proofs of the new build: 2 for each of the 253
    instances that both builds refute. The list status of 42 of the 253 is
    unknown.
  - Each of the 68 models satisfies every clause of its formula.
  - On the 94 instances of the Cook prover, the four runs write the same
    proof file.
  - On the 159 instances of the XOR stage, no two runs write the same proof
    file, with either build. The proof writer takes the XORs from a hash
    table, and the order of a hash table changes with each process. That
    was so before the recognisers, and nothing here changes it. The next
    section fixes the order.
  - `recheck.py` reports a failure for a stand-in program that writes a
    proof without a contradiction, and for one that prints a wrong model.
- **Cost.** 5,258 instances have the same answer from both builds. On them
  the whole process takes 2,158.8 s of processor time with the old build.
  With the new one it takes 2,215.6 s: 2.6% more, or 10.8 ms an instance.
  The difference of 56.8 s has a standard error of 8.9 s.
  - The share is largest on the short runs, as the table shows.
  - A formula of at most 1 million clauses takes 53 ns a clause more. A
    larger one, for which the Cook prover is off, takes 15 ns a clause
    more. On average the larger part is therefore the search for the new
    shape.
- **One pair of runs does not measure one instance.** The new build is
  higher by more than 0.2 s and 20% on 23 instances, and the old build on
  18. Both builds recover the same XORs on all 41.
  - At utility priority a process moves between cores of two speeds.
  - On some instances the work of the XOR stage changes from run to run,
    because the XORs come from a hash table. On four `preimage_80r`
    instances the instructions that one build executes differ by 3% to 6%
    between runs.
  - `remeasure.py` ran the 41 again, three times with each build in turn.
    The ratio of the least times, new build to old, has a median of 1.01,
    and 21 of the 41 are within 5%. Of the 23 where the new build was
    higher in the single pair, it is higher again on 13.
- **Instructions executed.** A count of instructions does not depend on
  the core. `instructions.py` counted them on 17 of the 41, two or three
  runs with each build.
  - `EDP3-40000` and `EDP3-60000`: the new build executes 15% and 14% more,
    1.6 and 2.3 billion instructions. `EDP3-60000` has 3.2 million clauses
    of three literals, and the search for implied XORs sorts them. Its
    least processor time of three runs goes from 2.40 s to 2.99 s.
  - Three `TT7F-34` instances: 8% to 9% more, 0.9 to 1.2 billion
    instructions. `TT7F-34-25` has 667,164 clauses of more than 20
    literals, and the search for pigeons reads them.
  - 8 other instances: 0.2% to 2.9% more.
  - The 4 `preimage_80r` instances: the counts of the two builds overlap.
  - The count stopped at 17 instances, when another session's jobs took the
    machine's cores. The other 24 have the repeated timings only.

| run of the old build | instances | old build | new build | more |
|---|---|---|---|---|
| under 0.2 s | 3,740 | 131.5 s | 142.2 s | 8.2% |
| 0.2 to 1 s | 983 | 466.6 s | 488.0 s | 4.6% |
| 1 to 3 s | 363 | 638.7 s | 649.6 s | 1.7% |
| over 3 s | 172 | 922.0 s | 935.7 s | 1.5% |

### Tests of the two recognisers

- **Against exhaustive search.** The unit tests compare the XOR rule with
  exhaustive search on 3,000 random formulas, and the pigeonhole shape on
  1,500. One in three of the 1,500 is changed: a clause of a hole removed,
  a binary clause added, or a clause added that repeats literals of the
  pigeons.
- **Through the solver and VeriPB.** The integration tests
  (`tests/implied_xor_and_graph_pigeonhole.rs`) run the solver's command
  line and VeriPB. Two runs on random formulas are not in the regular run:
  400 even-colouring formulas and 600 pigeonholes on bipartite graphs gave
  137 and 363 UNSAT answers. VeriPB verified all 500 proofs, and exhaustive
  search agreed with every answer it could check.
- **A long final sum.** The last step of the pigeonhole proof sums the
  pigeon clauses and the holes' constraints, at most 512 to a line. The
  proofs of the 35 instances that the shape matches in the run above need
  one line each. A test has sums of 513 to
  1,399 constraints. In a run outside the tests, a formula with 131,100
  pigeons has a sum of 262,199 constraints, written as 515 lines on three
  levels. VeriPB verifies each of these proofs.
- **Wrong versions.** 19 versions of the code ran against the tests in a
  copy of the sources (`wrong_versions.sh`, log
  `wrong_versions_2026-12-24.log`). Each has one change meant to give a
  wrong answer or a wrong proof.
  - 18 make a test fail.
  - 1 gives the same XORs as the code. It reads a clause as excluding the
    assignment that satisfies all its literals. Negating all four variables
    turns one reading into the other and keeps the parity of the sum.
  - The first round of 14 versions left a second one standing: "pigeons may
    share a literal". It gives no wrong answer, because it counts a shared
    literal as one more hole. It loses a match where another clause repeats
    literals of the pigeons. That round showed three cases without a test:
    such a clause, a binary clause written twice in place of a missing one,
    and the long final sum. Each has a test now, and that version fails.
- **The whole suite.** `cargo test --release` passes 486 tests with no
  compiler warning. 25 more tests are not in the regular run.

### Limits

- The XOR rule is for four variables. "Exactly three of six" has clauses of
  four literals and is not recognised.
- A candidate set of four is tried only where at most four subsets of three
  share its two smallest variables.
- The pigeonhole count is over all the pigeons. A formula in which some of
  the pigeons have too few holes among them, and the others have holes to
  spare, is not matched: that needs a set of pigeons that violates Hall's
  condition, found by matching.
- A hole with a literal and its negation is not taken, because no clause
  can exclude that pair. The count would hold there too.
- A pigeon has three or more literals. A clause of two literals is read as
  an exclusion.

## One formula, one run of the XOR stage

Until 24 December the XOR stage took its XORs in the order of a hash table.
Rust's standard hash table draws a new key in each process, so that order
changed from run to run. Two things changed with it.

- **The proof file.** On the 159 instances that the stage refuted before
  the recognisers, no two runs wrote the same file (the section above).
- **The work.** The number of instructions that a run executes changed by
  up to 7.9% from one run to the next (`preimage_80r_491m_160h_seed_391`).

Since 24 December one formula gives one proof file, and a run on it does
the same work every time.

### Two lists of XORs, two orders

The stage reads the XORs from the clauses in two places.

- `xor_gauss::recover_xors` makes the list for the elimination that gives
  the answer. The elimination is Gauss-Jordan over GF(2): each XOR is a
  row, and the pivot row of a column is added to every other row that has
  the column.
- `parity_pbp::recover_xors` makes the list for the proof. The proof
  writer eliminates again and records which XORs each row is a sum of. It
  stops at the first row that says 0 = 1. The XORs of that row are the
  refutation, and the proof derives each of them.

Each list is now in the order of the first clause of each XOR. The clauses
of one XOR need not follow each other in the file: the first one decides.

- **The proof writer** eliminates in that order. It is the order of the
  Python original, `tools/cook_parity_proof.py`, whose table keeps the
  order of insertion.
- **The elimination for the answer** takes its rows in a fixed scrambled
  order of its list. Row i gets the number that the mixing step of the
  SplitMix64 generator gives for i, and the rows are sorted by that number.
  The step is one-to-one on 64 bits, so no two rows get the same number.
- **The answer does not depend on the order of the rows.** The reduced
  system is the same for every order, and the stage reads the answer, the
  model and the forced variables from it.

### Why the elimination scrambles its rows

The pivot of a column is the first row that has the column. A row that the
pivot row is added to takes the pivot row's other variables. So the order
of the rows decides how many additions follow.

A probe build measured four orders. It is the solver of commit a407f95 with
a switch for the order (`patch_probe.py` in
`doc/competition/hash_tables_2026-12-24/`). `measure.py` ran it with the
Cook prover and the XOR stage on, a proof asked for and no engine, on 230
instances:

- the 190 instances of the two lists that the XOR stage answers, 173 UNSAT
  and 17 SAT;
- the 40 instances with XORs and no answer on which the stage took most
  processor time in the run of 23 December. They are in 12 families, and 39
  of them are on the anniversary list.

`measure.py` counts the instructions that a run executes, as `/usr/bin/time
-l` reports them. That count does not depend on the core or on the load of
the machine. The records are `order_2026-12-24.jsonl` and
`order_mix_2026-12-24.jsonl`, and `report.py order` prints the tables.

| order of the XORs | instructions on the 40, billions | against the hash table's order | greatest ratio on one instance | proofs of the 173 |
|---|---|---|---|---|
| hash table, first run | 2,066.8 | | | 130.62 MB |
| hash table, second run | 2,070.8 | | 1.08, between the two runs | 130.21 MB |
| first clauses | 2,449.7 | 18% more | 2.69 (`safe027_pso`) | 129.84 MB |
| variables | 2,478.7 | 20% more | 4.95 (`pals_lcr.8`) | 129.83 MB |
| first clauses, scrambled | 2,078.7 | 0.5% more | 1.06 (`preimage_80r`) | 130.10 MB |

The third column is against the mean of the two runs in the hash table's
order. The fourth is against the lower of those two runs on the instance.
The switch of the probe build sets the order of both lists at once. Its
scrambled order sorts the XORs by the scrambled number of their first
clause.

- **The order of the first clauses costs the elimination.** It is more than
  10% above the hash table's order on 18 of the 40 instances, and more than
  10% below on none.
- **The order of the variables costs as much.** It is more than 10% above
  on 20 and more than 10% below on 4. It halves the instructions on two
  `preimage_80r` instances.
- **The scrambled order has the work of the hash table's order.** It is
  within 6.2% on each of the 40. Two runs in the hash table's order differ
  by up to 7.9%.
- **The order of the first clauses gives refutations no larger than the
  hash table's order.** The orders differ on three lights-out instances
  only. There the refutation has 184, 768 and 882 XORs in the order of the
  first clauses. In the hash table's order it has 248 to 272, 986 to 1,100
  and 882 to 1,266. In the scrambled order it has 200, 1,064 and 882. In
  the order of the variables it has 184, 768 and 870: 12 XORs fewer on one
  instance. On the other 170 refuted instances every order gives a
  refutation of the same number of XORs.
- **A run with an answer does no more work in the order of the first
  clauses.** On the 190 instances with an answer a run executes 40.9
  billion instructions in that order and 41.3 billion in the hash table's
  order. On four lights-out instances it executes 14% to 18% fewer. In the
  order of the variables a run executes 40.5 billion, and 18% to 34% fewer
  on those four.
- **No answer changes.** The five runs of each instance give the same
  answer.

So the proof writer takes the order of the first clauses, and the
elimination for the answer takes a scrambled order. The order of the
variables measured a little better than the order of the first clauses on
the instances with an answer: 12 XORs fewer in one refutation, and 1% fewer
instructions on the 190. The switch set both lists at once, so the runs do
not say which list gives the 1%. The proof writer keeps the order of the
Python original. The next part measures the solver with both.

### The build with the fixed orders against the build before

`measure.py` ran the build of commit a407f95 and the build with the fixed
orders, each twice on every instance, with the Cook prover and the XOR
stage on and a proof asked for (`configs_compare.json`). It had VeriPB
check every proof, and it checked every model against every clause of the
formula. A proof file that VeriPB has checked for the instance takes that
verdict when a run writes it again.

**The 190 instances that the XOR stage answers**
(`compare_2026-12-24.jsonl`, `report.py compare`):

- **Answers.** The four runs of each instance give the same answer: 173
  UNSAT and 17 SAT.
- **Proofs.** VeriPB verifies the 692 proofs of the four runs.
- **Models.** Each of the 68 models satisfies every clause.
- **One proof file for one formula.** The build before writes the same
  file in both runs on 14 instances, the `ecgrid` ones. The build with the
  fixed orders does so on all 173.
- **Size.** The proofs of a run take 129.84 MB with the fixed orders, and
  130.01 and 130.14 MB in the two runs before. VeriPB takes 34.2 s on them,
  and 32.3 and 32.2 s before.
- **Work.** On the 173 refuted instances the build with the fixed orders
  executes 39.50 billion instructions and the build before 39.45 billion,
  the lower run of each. By instance it executes from 2.7% fewer to 1.5%
  more.
- **From run to run.** 57 instances have runs of more than 200 million
  instructions. On them the two runs of the build before differ by up to
  16.7%, and the two runs with the fixed orders by at most 0.6%. On the
  shorter runs the two runs differ by up to 3.7 million instructions. A
  hash table still takes a key of its own in each process, so a lookup
  does not take the same steps in two runs.

**The 40 instances on which the stage takes longest**
(`compare_heavy_2026-12-24.jsonl`):

- Neither build answers any of the 40, in any of the four runs.
- **Work.** The build with the fixed orders executes 2,065.0 and 2,065.1
  billion instructions in its two runs. The build before executes 2,069.0
  and 2,065.3 billion.
- **By instance.** The lower run with the fixed orders is from 2.7% below
  to 5.0% above the lower run before.
- **From run to run.** The two runs of the build before differ by up to
  4.8% on one instance. The two runs with the fixed orders differ by at
  most 0.6%.

**A sample of the instances with XORs and no answer**
(`sample_2026-12-24.jsonl`, `report.py sample`):

- The run of 23 December has 3,492 such instances. The sample is every
  17th of them, 205 instances with 1 to 167,678 XORs, one run of each
  build.
- Both builds give no answer on each of the 205 and recover the same
  number of XORs.
- The build with the fixed orders executes 845.2 billion instructions and
  the build before 844.4 billion: 0.1% more. By instance it executes from
  1.7% fewer to 3.5% more. One run of 39 million instructions is outside
  that range, with 5 million more.
- On the three instances with more than 100,000 XORs it executes 2.0% to
  2.3% more: it sorts the XORs twice.
- **A first version of the change sorted every group of clauses**, not
  only the XORs. A formula has one group for each set of variables that
  some clause has, and it can have millions of them. That version executed
  3.4% more instructions on the sample, and 11.2% more on one instance
  (`sample_v1_2026-12-24.jsonl`). The sample showed it. The comparison on
  the 190 instances with an answer did not, because their runs are short.

**Without a proof asked for** (`noproof_2026-12-24.jsonl`, `report.py
noproof`):

- The run has the same 190 instances: the build before once, and the
  build with the fixed orders twice. Without a proof the stage also
  propagates the variables that its elimination forces.
- Each of the three runs gives the answer that the instance gets with a
  proof asked for.
- Each of the 51 models satisfies every clause.

### Tests of the orders

- **The stage's list.** `the_xors_come_in_the_order_of_their_first_clauses`
  in `xor_gauss.rs` has 300 XORs whose clauses are not in the order of
  their variables. Every second XOR is written between the first clause of
  another XOR and its other three. One more set of variables has the
  clauses of both XORs. The list must be in the order of the first
  clauses, and a second call must give the same list.
- **The elimination.**
  `the_reduced_system_is_the_same_for_every_order_of_the_xors` has 20
  random systems of 20 to 58 XORs on 40 variables, some consistent and
  some not. The list, the reversed list and a rotated list must give the
  same pivot variables and the same verdict on 0 = 1. In a consistent
  system they must give the same pivot rows too.
- **The proof writer.** `one_formula_gives_one_refutation_and_one_proof`
  in `parity_pbp.rs` has a cycle of 40 XORs written out of order. The list
  must be in the order of the first clauses, the refutation must be all 40
  in that order, and a second call must write the same bytes. In a second
  formula two triangles are inconsistent, and the refutation must be the
  one that is complete first by first clauses.
- **Through the solver.**
  `the_xor_stage_writes_one_proof_file_for_one_formula` runs the solver
  three times on each of two formulas, a cycle of 60 XORs and an even
  colouring. The three proof files must be the same, and VeriPB verifies
  the first.
- **One process is enough to see the fault.** Each hash table of Rust's
  standard library takes a key of its own, so two calls in one test see
  two orders.
- **Wrong orders.** `wrong_orders.sh` ran 13 versions of the code against
  these tests in a copy of the sources (log
  `wrong_orders_2026-12-24.log`). Each has one change.
  - 10 give a list in another order, 5 for each list: the hash table's
    order, the order of the variables, the order of the last clauses, the
    reverse order, and the two XORs of one group in the other order. Each
    makes the test of its list fail. The hash table's order in the proof
    writer makes the test through the solver fail too.
  - 2 give the elimination wrong rows: one XOR left out, and every second
    XOR taken twice. They make 12 and 9 tests fail.
  - 1 takes the rows of the elimination in the order of the list, without
    the scramble. It passes, and it must: the reduced system is the same.
    No test can see the scramble; the measurements above are its reason.
- **The whole suite.** `cargo test --release` passes 490 tests with no
  compiler warning. 25 more tests are not in the regular run.

### Limits

- The scrambled order was chosen on 40 instances, 39 of them of one list.
- The comparison ran the Cook prover and the XOR stage, not the whole
  solver, on the 190 instances with an answer, the 40 and the sample of
  205, not on all 5,680. The order of the rows cannot change an answer; the
  runs test the code that orders them.
- The proof writer's order is the order of the clauses in the file. The
  same clauses in another order can give another refutation.
- The order of the variables was not measured for the proof writer alone.
  The probe build's switch set the order of both lists at once.
- The work of the elimination still changes by a factor of up to 5 with
  the order of its rows. A pivot rule that takes the row with the fewest
  variables was not tried.
- The other tactics that write a certificate, linmod and sim, were not
  checked for changes from run to run. The Cook prover's proofs were the
  same in four runs on 94 instances (the section above).

## What hashing costs before the engine

Greg asked on 24 December how much time the solvers take on hashing, and
whether FxHash would make them much faster. FxHash is the hash function of
the Rust compiler's own tables: a rotation, an XOR and a multiplication for
each word of the key. Rust's standard hasher is SipHash-1-3, which resists
chosen keys and takes more instructions.

**The time before the engine is 0.09% of a run.** Only that time can
change: the hash tables in question are in the tactics, which are in Rust,
and the engine (satsuma and kissat) is in C and C++.

- In the second full run of the scored 2026 list, 323 instances go to the
  engine. The solver takes 483 s before the engine on them, 1.5 s an
  instance on average and 14.4 s at most. Their whole runs take 521,075 s.
- The tactics answer the other 77 instances in 730 s. The sim tactic takes
  728 s of that on 49 instances.

**FxHash saves 7.5% of that time.** `fx_patch.py` rewrites a copy of the
sources so that every hash table of the library and of the solver's main
program uses the hasher of the `fxhash` crate, version 0.2.1. The build of
that copy ran against the probe build, which has the standard hasher, with
every tactic on, up to the point where the engine would start
(`hashing_2026-12-24.jsonl`, `report.py hashing`). The 42 instances are the
40 of the scored list with the longest time before the engine, which have
57% of the 483 s, and two that sim answers.

| | standard hasher | FxHash | less |
|---|---|---|---|
| instructions, billions | 5,110.7 | 4,836.9 | 5.4% |
| cycles, billions | 1,340.1 | 1,239.6 | 7.5% |
| processor time, s | 401.1 | 371.1 | 7.5% |

- The two builds give the same answer on each of the 42.
- By instance FxHash executes 0.4% to 14.4% fewer instructions, 6.1% at
  the median. Sim answers three of the 42: the two, and
  `preimage_80r_486m_160h_seed_306`, which it answers since 22 December. On
  them FxHash executes 0.4% to 0.9% fewer. The ESIM certificate of
  `mdp-32-12-unsat` is the same file from both builds.
- Both builds took the XORs in the order of the first clauses, so that the
  XOR stage did the same work in both. That order costs the elimination
  more on some instances (the section above). With the scrambled order the
  time before the engine is shorter there, and the share of hashing a
  little larger.
- The processor time is longer than in the full run, because another
  session's jobs held every core during the measurement.
- At 7.5%, FxHash would save about 36 s of the 483 s before the engine on
  the scored list. At the 0.4% to 0.9% measured on sim's answers it would
  save 3 to 7 s of the 730 s of the tactics' answers. Together that is
  about 40 s of the 521,805 s of the full run, or 0.008%.

**Where the time before the engine goes.** `profile.sh` sampled the build
with the standard hasher every millisecond on four of the 42 instances
(`profile_2026-12-24.txt`).

| instance | SipHash | hash table | allocator | the solver's module with most samples |
|---|---|---|---|---|
| `Large-result_b23.af_303` | 12.9% | 1.6% | 21.9% | circuit stage, 46.0% |
| `cabp-V-nos6.mtx.rnd-k331` | 2.7% | 2.4% | 40.4% | circuit stage, 21.3% |
| `baseballcover11with22_and2positions` | 0.8% | none seen | 50.2% | circuit stage, 10.5% |
| `SC23_Timetable_C_481_E_50_Cl_32_D_6_T_50` | 4.1% | 2.0% | 33.5% | sim, 14.9% |

- "SipHash" is the standard hasher's function that takes the key's bytes.
  "Hash table" is the table's own functions. The compiler puts some of
  both inside their callers, so the two shares are lower bounds. The list
  has the functions with five samples or more.
- "Allocator" is malloc and free of the system and the other functions of
  its library. It takes 22% to 50% of the samples, more than hashing on
  each of the four.
- The profiled build took the XORs in the order of the first clauses.

**The hasher is not changed.** The gain is too small to pay for a change
of every table. One more fact speaks for an explicit order and against
FxHash as the fix of the section above. FxHash has no key, so a table's
order is the same in every run: on the one formula tried, `marg2x2`, the
FxHash build wrote the same proof file in two runs. That order depends on
the hash function and on the version of the table, so a change of either
would change every proof.

## Certificates

Every SAT answer is a model, checked by the solver and again by the harness.
UNSAT answers:

| tactic | certificate | checker | accepted by the competition |
|---|---|---|---|
| cook | VeriPB | veripb | yes |
| xor | VeriPB | veripb | yes |
| circuit | DRAT | drat-trim, dpr-trim | yes |
| linmod | VeriPB | veripb | yes |
| linmod | LINP | `linp_check`, proved sound in Lean; `linp_check_rs`, Rust verified with Verus | no; new |
| sim | ESIM | `esim_check`, proved sound in Lean; `esim_check_rs`, Rust verified with Verus | no; new |

Two gaps were found while doing this, and both are closed. With a proof
asked for, the XOR stage now gives no verdict when its proof writer
declines, and the formula goes on to the engine: in `hydra_star_satsuma`
from the start, and in `hydra_circuit_satsuma` since and_i_try commit
49af2a7 (29 November).

- The XOR stage answered UNSAT without a certificate when its proof writer
  declined, and the proof writer recovered only complete XOR encodings of two
  or more variables. A refutation that needs unit clauses was not certified.
  That was the case for the two lights-out instances with the totalizer
  encoding and a pinned corner, 23 and 24, one of which is a unique win in
  the paired run. A unit clause is now the XOR on one variable: one of its
  two inequalities is the clause itself and the other is a literal axiom.
  Both instances now get a proof that VeriPB verifies, with 968 and 906 XORs
  in the refutation.
- The sim tactic showed formulas unsatisfiable by exhaustion and had no
  format to say so in. ESIM is that format.

### LINP

A LINP certificate shows that a CNF is unsatisfiable because its clauses
contain a system of linear equations modulo p with no solution. It names
three things, and the checker verifies each against the clauses.

1. Field variables. A field variable is a list of p literals of the CNF,
   literal a meaning "the variable has value a". The checker needs only that
   one of them is true in every model: a clause of the CNF all of whose
   literals are among them, or two of them that are complementary.
2. Equations `sum coef_i * var_i = rhs (mod p)`. For every tuple of values
   that violates an equation the certificate names a clause of the CNF every
   literal of which is the negation of "var_i has value a_i" for some i.
3. A multiplier per equation such that the multiplied equations sum to
   `0 = c (mod p)` with c not 0.

The text format has one item per line. Clause indices count from 1 in file
order. Field variables are numbered from 1 in the order of their `v` lines.
Lines starting with `c` are comments. The `1` after `linp` in the header is
the format's version number: the format has had no other, and both checkers
exit 2 on a certificate with another word in that place.

```
linp 1 <p> <number of field variables> <number of equations>
v <clause index, or 0 for a complementary pair> <lit_0> ... <lit_{p-1}>
e <multiplier> <rhs> <k> <var_1> <coef_1> ... <var_k> <coef_k> <hint> ...
```

The hints of an equation are one clause index per violating tuple, the
tuples in lexicographic order with the first variable most significant.

The smallest example, `x = 1` and `x = 0` over GF(2) in the Boolean encoding
(`proof/Linp/examples/bool.cnf` and `bool.linp`):

```
p cnf 1 2            linp 1 2 1 2
1 0                  v 0 -1 1
-1 0                 e 1 1 1 1 1 1
                     e 1 0 1 1 1 2
```

Why it is sound. From a model read a value for each field variable, the
position of its first true literal. These values satisfy every equation,
because a violating tuple would make the clause named for it false. The sum
of the multiplied equations is then `0 = c`, which nothing satisfies. The
argument never uses that p is prime, that a variable has only one true
literal, or that the equations are all the formula says.

A certificate is linear in the size of the clauses it cites. On an
inconsistent chain of 2,000 variables modulo 3 the refutation sums 409
equations, the certificate is 39 KB, and the checker takes 0.04 s.

#### LINP against VeriPB: the cost of a check

On 5 December the two certificates of the same refutations were checked
side by side: `tools/prototypes/linp_vs_pbp/linp_vs_pbp.py`, results in
`runs_2026-12-05.jsonl` beside it. The systems are random and inconsistent,
in the one-hot encoding with one clause per violating tuple; the first
three have the at-most-one clauses as well. For scale: the 12
linear-equations instances of the scored 2026 list each have 1,200 Boolean
variables and 21,040 clauses (400 variables modulo 3, 360 equations of four
terms, rank 360), and all 12 are satisfiable. The first system below has
24,280 clauses (420 equations on 400 variables); the largest has 1,271,500.

veripb 3.0.2 checked the VeriPB proof; the Rust checker verified with Verus
(`linp_check_rs.ait-c31ecb8`) and the Lean checker (`linp_check.ait-f9c61a9`)
checked the LINP certificate. Each check ran three times, the checkers
interleaved, under `/usr/bin/time -l` on the efficiency cores of an Apple M4
Pro (`taskpolicy -b`). The table gives the least CPU time and instructions
retired and the largest peak memory footprint. All three checkers verified
every certificate in every round.

| system | equations in the refutation | VeriPB / LINP | CPU s, veripb / Rust / Lean | instructions, millions | peak memory, MB |
|---|---|---|---|---|---|
| p = 3, 4 terms, at-most-one clauses, 400 variables | 228 | 997 / 82 KB | 0.26 / 0.01 / 0.16 | 751 / 93 / 1,005 | 30.3 / 3.1 / 7.9 |
| the same, 1,000 variables | 566 | 2,558 / 214 KB | 0.79 / 0.03 / 0.42 | 1,850 / 213 / 2,627 | 73.0 / 5.9 / 17.3 |
| the same, 2,000 variables | 1,163 | 5,377 / 459 KB | 1.72 / 0.07 / 0.96 | 3,800 / 426 / 5,380 | 138.2 / 12.0 / 34.2 |
| p = 3, 4 terms, 2,000 variables | 1,196 | 5,533 / 464 KB | 1.99 / 0.09 / 1.17 | 3,800 / 411 / 5,271 | 137.8 / 11.7 / 33.6 |
| p = 5, 3 terms, 2,000 variables | 969 | 3,752 / 690 KB | 1.94 / 0.10 / 1.73 | 3,217 / 474 / 7,508 | 175.0 / 17.5 / 53.3 |
| p = 7, 3 terms, 2,000 variables | 1,077 | 7,175 / 2,238 KB | 4.91 / 0.28 / 4.75 | 7,955 / 1,347 / 22,829 | 430.3 / 47.5 / 146.6 |
| p = 11, 3 terms, 1,000 variables | 583 | 8,324 / 5,078 KB | 10.07 / 0.53 / 8.72 | 14,091 / 2,714 / 46,776 | 753.0 / 94.3 / 305.7 |
| p = 11, 2 terms, 2,000 variables | 39 | 99 / 30 KB | 0.68 / 0.06 / 0.94 | 1,069 / 396 / 5,373 | 164.0 / 16.0 / 42.2 |

- The Rust checker takes 11 to 26 times less CPU time than veripb (its
  0.01 s on the first system is at the resolution of the timer), 2.7 to
  9.2 times fewer instructions and 8 to 12 times less memory. The smallest
  ratios are on the last system: its refutation is small, so reading the
  formula is most of the work.
- The Lean checker takes 2.5 to 4.2 times less memory than veripb but no
  less time: 0.5 to 1.4 times veripb's CPU time and 1.3 to 5.0 times its
  instructions.
- LINP is 12 times smaller than the VeriPB proof modulo 3, 5.4 times modulo
  5, 3.2 times modulo 7 and 1.6 times modulo 11 with three terms. For an
  equation of k terms LINP has a hint for each of the (p - 1) p^(k-1)
  violating tuples; the VeriPB proof has about 2.5 p^(k-1) lines of
  reverse unit propagation, each longer.
- Most of veripb's memory is the formula. A least-squares fit over the eight
  systems gives 520 bytes a clause plus 9.4 bytes a byte of proof plus
  25 MB. In all veripb uses 590 to 1,250 bytes a clause, the Rust checker 70
  to 130 and the Lean checker 180 to 330. By the fit, deleting the case
  trees' constraints in the proof would save at most the proof's share,
  about 40% of the memory modulo 3 and 10% modulo 11.
- linmod's elimination, not a checker, set the largest size: a system of
  5,000 variables with four terms an equation took linmod over 8 minutes,
  and it was dropped from the run.

The 2026 main track accepts VeriPB and not LINP, so the solver writes VeriPB
by default and LINP with `--linmod-proof linp`.

### The checker and its proof

`proof/Linp/Basic.lean` is the checker, about 70 lines of definitions over
Lean's core library. `proof/Linp/Sound.lean` proves

```lean
theorem check_sound (f : Cnf) (c : Cert) (h : check f c = true) : Unsatisfiable f
```

where formulas and unsatisfiability are defined in `proof/SatCert/Cnf.lean`,
which every checker of the directory shares:

```lean
abbrev Lit := Int                      -- a DIMACS literal
abbrev Clause := List Lit
abbrev Cnf := Array Clause             -- the clauses in file order
abbrev Assignment := Nat → Bool

def litTrue (a : Assignment) (l : Lit) : Bool :=
  if 0 < l then a l.natAbs else if l < 0 then !(a l.natAbs) else false
def clauseTrue (a : Assignment) (c : Clause) : Bool := c.any (litTrue a)
def Satisfies (a : Assignment) (f : Cnf) : Prop := ∀ c ∈ f, clauseTrue a c = true
def Unsatisfiable (f : Cnf) : Prop := ∀ a : Assignment, ¬ Satisfies a f
```

The proof has no `sorry`, and Lean reports that it rests on `propext`,
`Classical.choice` and `Quot.sound` only. The build prints that line.

`proof/LinpCheck.lean` is the command-line front end, `linp_check FORMULA.cnf
CERTIFICATE`. It prints `s VERIFIED UNSAT` and exits 0, or `s NOT VERIFIED`
and exits 1.

What is trusted:

- Lean's kernel, compiler and runtime.
- The DIMACS reader `parseCnf` in `proof/SatCert/Dimacs.lean`, about 30
  lines. The theorem is about the formula it returns. It is written to err only on the safe side: every clause it
  returns is a clause of the file, and a formula with fewer clauses is no
  easier to refute. A line starting with `%` ends the formula.
- Nothing about the certificate reader. The theorem holds for every
  certificate, so a misread certificate can only fail to check.

Build and test:

```bash
cd proof && lake build Linp linp_check
```

```bash
sh proof/Linp/examples/check.sh
```

The examples are three certificates that verify and ten that must be
rejected: a changed multiplier, a changed right-hand side, a wrong, missing,
extra or swapped hint, a certificate for another formula, a variable with no
true literal, and a file with the old SATLIB end marker.

Before it answers UNSAT the solver checks its certificate with
`hydra_star::linp::check`, which since 29 November runs the LINP checker
verified with Verus (below) on the certificate's text. Until then it was
the solver's own unverified copy of the check. The Lean proof found one
place where that copy was looser than the Lean checker: it took `0` and
`-0` for a complementary pair.

### VeriPB proofs for linmod

`src/hydra_star/linmod_pbp.rs` writes the refutation as a VeriPB proof. It
follows Gocht and Nordström's parity proofs with p in place of 2. For an
equation with integer form S it introduces by reification the unary digits
of (S - b) / p and a literal z that says `S - p * digits = b`, derives the
unit clause z by cases over the tuples with one reverse-unit-propagation
step a case, and closes by summing the multiplied equalities and dividing by
p.

A case is a tuple of values. For a tuple that satisfies the equation, unit
propagation must make every other value of each term false, so that S is
fixed. The at-most-one clauses do that, and modulo a prime the clauses that
forbid the violating tuples do it too. Take a term with coefficient c and
value a, and another value a'. The tuple with a' in place of a changes the
sum by `c (a' - a)`, which is not 0 modulo a prime p when c is not 0. So
that tuple violates the equation, and the clause that forbids it (the LINP
certificate's hint for it) is unit under the tuple's other values and makes
a' false. A term with coefficient 0 has no literal in S. The proof thus
needs no at-most-one clause for a prime modulus. `linmod_pbp::supported`
asks for them only for a composite one, where `c (a' - a)` can be 0 with a'
not a; linmod's moduli are the primes from 3 to 251. Until 5 December
`supported` asked for them for every modulus, and the solver wrote LINP
where one was missing.

VeriPB 3.0.2 verifies the solver's proofs on every inconsistent system
tried with the at-most-one clauses in the formula: moduli 3, 5 and 7, up to
2,000 variables and 409 equations in the refutation. For that largest one
the proof is 457 KB and takes 0.84 s to check, against 39 KB and 0.04 s for
the LINP certificate. The LINP section above compares the two on eight more
systems, with their memory.

Without the at-most-one clauses, tested on 5 December with VeriPB 3.0.2:

- Proofs that first add the missing at-most-one clauses, each by
  redundance-based strengthening, `red +1 ~x1 +1 ~x2 >= 1 : x2 -> 0 ;`,
  verify on 14 systems without at-most-one clauses: moduli 3, 5 and 7, 2
  to 2,000 variables, scopes shared by two equations, four terms, a scope
  with no tuple left. The same proofs with those steps replaced by a copy
  of the first clause verify as well, so the steps are not needed.
- `cargo test --release --test star_2026_rules -- --ignored --nocapture`:
  400 random inconsistent systems without at-most-one clauses, 100 each
  modulo 3, 5, 7 and 11, on 4 to 10 variables. A scope of k = 2 to 4
  variables carries 1 to k - 1 equations, and in one scope out of four a
  variable has coefficient 0 in all of them. VeriPB verifies all 400 proofs,
  19 MB in all; the test takes 18 s under `taskpolicy -b`. Of the
  refutations, 297 have leaves for tuples that satisfy an equation, 192,485
  such leaves in all; 193 have an equation of 2 terms, 213 of 3 and 182 of
  4; 296 an equation with a coefficient 0; 152 two equations on one scope;
  285 a variable with coefficient 0 in every equation of its scope. The
  other 103 are one equation on a scope with no tuple left. An earlier
  generator, with one to three equations on any scope, gave 400 of 400 as
  well. The regular run checks 24 such systems.

`tools/prototypes/linp2pbp.py` is the same construction as a standalone
translator from a LINP certificate to a VeriPB proof. It still requires the
at-most-one clauses.

### ESIM

An ESIM certificate shows that a CNF is unsatisfiable because its clauses
spell out a circuit with few inputs and no input pattern passes every
clause. The checker verifies the reading of the circuit against the clauses
and then tries every pattern itself. It names four things.

1. Constants: literals true in every model, in an order in which each is
   forced by a clause of the formula that contains it and whose every other
   literal is false by the constants before it. This is unit propagation,
   written out.
2. Inputs: the n variables whose 2^n patterns are tried.
3. Gates, in evaluation order. A gate says that a variable is a function of
   up to four earlier variables, given by its truth table. It cites clauses
   of the formula. The checker checks the gate under each of the sixteen
   assignments of its arguments: one of the cited clauses must have every
   literal false, by the arguments and the constants, except the literal
   that gives the output the function's value. XOR, buffer or inverter, and
   AND with any polarities have short forms.
4. Test clauses: clauses of the formula over inputs, constants and gate outputs.

```
esim 2 <nv> <inputs> <constants> <gates> <tests>
k <literal> <clause>                  a constant and the clause that forces it
i <variable> ...                      inputs
g 4 <table> <out> <a> <b> <c> <d> <clause> ...
                                      out = bit a + 2b + 4c + 8d of the table, 0 to 65535
g 3 <table> <out> <a> <b> <c> <clause> ...
                                      out = bit a + 2b + 4c of the table, 0 to 255
g x <k> <out> <a> <b> <clause> ...    out = a xor b xor k
g b <k> <out> <a> <clause> ...        out = a xor k
g a <out> <a> <b> <clause> ...        out = a and b, as literals
t <clause> ...                        test clauses
```

The `2` after `esim` is the format's version number, and both checkers
exit 2 on a certificate with another word in that place. Version 1, from
the format's first commit on 28 November until 2 December, wrote `g t`
where version 2 writes `g 3` and `g u` where it writes `g 4`, and was the
same otherwise. Greg's reason for the change, 2 December: the digit says
how many arguments the table has, where `u` was only the letter after `t`,
and `t` is left with one meaning, the test line. The solver writes
version 2 and both checkers read version 2 only. `tools/esim1to2.py`
rewrites a version 1 certificate as version 2, changing the header's
second word and the second word of those gate lines. The certificates
kept from the runs up to 30 November are version 1 files, and the checkers
of those days read them: copies are in `sat_benchmarks/runs/bin/` (below).

Clause indices count from 1 in file order and `nv` bounds the variables.
In a `g a` line a negative number is a negated variable, so
`g a -7 -3 -5 ...` says that variable 7 is the OR of variables 3 and 5. The
`g 3`, `g x`, `g b` and `g a` lines are short forms of `g 4` lines: the
reader turns each into its table, with the unused arguments repeating `a`.
`g 3 150 d a b c` is `d = a xor b xor c`, `g 3 234 s p d q` is
`s = p or (d and q)`, a gate of a counter, and `g 4 43136 x a b c d` is
`x = a and majority(b, c, d)`.

The first word of a line is a letter: `k` a constant, and not `c`, which
starts a comment line, `i` inputs, `g` a gate, `t` the clauses tested,
which are the test clauses. The second word of a `g` line says how the
line states the gate's function: `3` its truth table on three arguments,
`4` its truth table on four, `x` XOR, `b` buffer, a copy of the argument
or its negation, and `a` AND. The solver writes an AND/OR gate as `g a`,
an XOR on three variables as `g x`, on two as `g b`, and on four as `g 3`
with the table 150 or 105; a table gate is `g 3` with at most three
arguments and `g 4` with four.

The checker accepts when, under every input pattern, some test clause is
false.

Why it is sound. A model of the formula has values on the inputs, and those
are one of the patterns tried. The constants have the model's values,
because the clauses that force them are true in the model. Each gate's
output has the model's value, because its clauses are true in the model and
force the output to the gate function of the arguments. So the evaluation
reproduces the model, and the test clause found false under that pattern is
false in the model.

The checker tries the patterns 2^14 at a time. A signal is a natural number
below 2^(2^14) whose bit i is the variable's value under pattern i of the
block, and a gate is a few bitwise operations on arbitrary-precision
naturals: one for each of the sixteen functions of two arguments, for three
arguments a choice by the third between two such functions, and for four a
choice by the fourth between two functions of three. There are shortcuts for
the XOR of three and for tables that ignore an argument or are zero on half
their entries.

The blocks are cut into 64 ranges, and each range runs as a Lean task, so
the checker uses every core it is given. In Lean's logic a task's value is
the value of the function it runs, so the soundness theorem covers the
parallel checker as compiled; one lemma shows that the 64 ranges cover every
block. On a 28-input miter shared efficiency cores took the check from
24.5 s to 9.0 s.
The proof follows one bit of one block: the bit and block of the model's
pattern.

`proof/Esim/Basic.lean` is the checker, about 160 lines of definitions over
Lean's core library.
`proof/Esim/Sound.lean` proves

```lean
theorem check_sound (f : Cnf) (c : Cert) (h : check f c = true) : Unsatisfiable f
```

with the same `Cnf` and `Unsatisfiable` as LINP's theorem, no `sorry`, the
same three axioms, and no library beyond Lean's core: it builds in seconds
without Mathlib. `proof/EsimCheck.lean` is the front end, `esim_check
FORMULA.cnf CERTIFICATE`, with the same output and the same trust as
`linp_check`.

```bash
cd proof && lake build Esim esim_check
```

```bash
sh proof/Esim/examples/check.sh
```

The examples are miters of two adders, a parity-with-noise formula in the
encoding of the mdp family, and a miter of two forms of
`a and majority(b, c, d)`. Nine certificates verify: for 8, 24 and 8 inputs
with 8 constants, and the parity formula, each written once by the solver
and once by the generator of the formula, from its construction, and the
majority miter, with one gate of four arguments. The parity certificate
from the construction has 22 `g 3` lines: twelve XORs on four variables and
ten table gates of the counter.
Thirteen must be rejected: a gate with the wrong function, two tables with
one entry flipped, a gate citing another gate's clauses, a missing input, a
constant no clause forces, no test clause, a test clause that every pattern satisfies,
and five certificates for satisfiable formulas: the adder miter with a bug,
the parity formula allowing one more disagreement, and the majority miter
with a bug. Two of these are well formed, describe the circuit truthfully,
and fail only in the sweep.

A certificate is linear in the clauses it cites: 32 KB for a miter of 1,004
gates. Checking costs the sweep again, at about 1.5 ns for each 64 patterns
of each gate.

Before it holds a certificate the solver runs the checks that need no
sweep, `EsimCert::check_static`, which since 29 November runs those of the
ESIM checker verified with Verus (below) on the certificate's text.

### The checkers in Rust, verified with Verus

`verus/` is a cargo package, `certcheck`: the same two checkers written in
Rust and verified with Verus 0.2026.11.22, in `verus/src/linp.rs` and
`verus/src/esim.rs`, with the command-line checkers `linp_check_rs` and
`esim_check_rs` in `verus/src/bin/`. They read the same certificates as the
Lean checkers and print the same verdict lines. In each module, the function
`check` is verified to satisfy

```rust
ensures r ==> unsatisfiable(cnf_view(f@))
```

where `verus/src/cnf.rs` defines literals, clauses, models and
unsatisfiability as `proof/SatCert/Cnf.lean` does. Since 2 December
`verus/src/esim.rs` has a second such function, `check_threads`, the ESIM
check with the sweep divided among threads (below); it is verified to
satisfy the same condition. Verus proves the Rust
itself, and rustc compiles the same functions, so nothing stands between the
code that was proved and the code that runs.

The solver depends on the package and calls the verified functions on the
text of its own certificates, read back by the checkers' own readers:
`certcheck::linp::check` before linmod answers UNSAT, and
`certcheck::esim::check_static`, the part of `certcheck::esim::check`
before the sweep, before sim holds a certificate. A cargo build compiles the
package from the same source with the proofs erased: the `verus!` macro of
the crate `verus_builtin_macros` drops specifications and proofs when Verus
is not the compiler. The crates `vstd`, `verus_builtin` and
`verus_builtin_macros` come from crates.io at the versions of the Verus
release, and the build works with the stable toolchain. So a check by
`linp_check_rs` or `esim_check_rs` is a run of compiled Rust, and Verus
takes no part in it.

What the compiler has after the macro, seen on 5 December with rustc
1.94.0 for the source of commit c808440: in `verus/`, `cargo rustc
--release --lib --target-dir DIR -- --emit=mir` writes the body of every
function the crate compiles to `DIR/release/deps/certcheck-*.mir`. A
directory of its own keeps the build away from the checkers' binaries in
`verus/target/`. All 66 executable functions of the library
(`verus/src/*.rs`) are there, and none of its 101 specification functions
and 72 proof functions. No line names a lemma, `unsatisfiable`,
`cnf_view`, `range_covered`, `done_ok`, `holds_mix` or `same_out`. The
ghost types in the bodies are the `Ghost` of five parameters, one of
`gate_word`, two of `inc_plan`, one of `gate_lists` and one of
`input_row`, and the invariant
and the permissions of the two atomics of `sweep_threads`; none holds
data. The 137 run-time checks in the bodies are rustc's own: 132 on an
index and 5 on a divisor. Before the sweep from block to block (below)
the counts were 56, 84 and 50 functions and 106 checks. The loop for AND
gates changed none of the counts: it is a closure and a branch of
`gate_word`. The lists of gates added two executable functions, four
specification functions, one proof function and four checks on an index.
The test rows put `test_rows` in the place of `any_false_at`, and added
one proof function and four checks on an index.

```bash
sh verus/build.sh
```

The script verifies the package with `--no-cheating`, which makes Verus
reject `assume`, `admit`, `external_body` and assumed specifications
anywhere in the verified code: 265 obligations in 7 s. Verification needs
the Verus release named in the script and the Rust toolchain it pins,
1.100.0. Then it builds the two binaries with cargo into
`verus/target/release/`.

```bash
sh proof/Linp/examples/check.sh "$PWD/verus/target/release/linp_check_rs"
```

```bash
sh proof/Esim/examples/check.sh "$PWD/verus/target/release/esim_check_rs"
```

Both give the expected verdict on every example: 13 for LINP, 22 for ESIM.

`tools/gbd/check_certs.py`, which checks a run's answers outside the
solver, writes `checkers.json` into the run's records: each checker's path
and the sha256 of its binary. The runs of 29 and 30 November name
`esim_check_rs` a08e57ff… and `linp_check_rs` ea8efc2b…: the builds of
commit 3914904, the last to change `verus/` before 2 December. With rustc
1.94.0, `cargo build --release --bins` in `verus/` at that commit gives
both hashes again, also into another target directory (checked
2 December). Copies of the two binaries are in `sat_benchmarks/runs/bin/`,
where the scheduler keeps each run's solver binary, as
`esim_check_rs.ait-3914904` and `linp_check_rs.ait-3914904`. On 2 December
the ESIM checker got its threads (below): commit f7a7d41, whose build is
222801f9…. The source of the LINP checker did not change, but its binary
did, to 1bf4be05…: both binaries are built from the one library, and
their symbols show that rustc inlined some of the readers' generic
functions differently. Its 13 examples give the same verdicts. Copies of
these two builds are beside the others, as `esim_check_rs.ait-f7a7d41`
and `linp_check_rs.ait-f7a7d41`. The Lean ESIM checker the runs name,
924d57f8…, is the build of commit f9c61a9, kept as
`esim_check.ait-f9c61a9`. All of these read version 1 of the ESIM format.
The checkers built since the format's version 2, later the same day, read
version 2 only. The first of them are the Rust checker of commit 1beaf2f,
e437bf63…, kept as `esim_check_rs.ait-1beaf2f`, and the Lean checker of
commit 706ced9, abce031e…, kept as `esim_check.ait-706ced9`. Since the
sweep from block to block (below) the Rust checkers are the builds of
commit 81976a9, `esim_check_rs` 9495fb89… and `linp_check_rs` 46cb2feb…,
kept as `esim_check_rs.ait-81976a9` and `linp_check_rs.ait-81976a9`. The
loop for AND gates, commit 93bb7ef, changed `esim_check_rs` to 32480220…,
kept as `esim_check_rs.ait-93bb7ef`, and left the binary `linp_check_rs`
as it was. The lists of gates, commit c31ecb8, changed `esim_check_rs` to
6b8801b9… and `linp_check_rs` to 15998f38…, kept as
`esim_check_rs.ait-c31ecb8` and `linp_check_rs.ait-c31ecb8`. The source of the
LINP checker is as it was; its binary changes with the library around it.
Rows of 128 words and the test rows, commit c808440, changed
`esim_check_rs` to 78ebbb18…, kept as `esim_check_rs.ait-c808440`, and left
`linp_check_rs` at 15998f38…, also kept as `linp_check_rs.ait-c808440`.
The Lean checker did not change with any of the four commits.

What is trusted is not the same as for the Lean checkers:

- Verus's translation of Rust into verification conditions, Z3's answers,
  rustc, and the specifications vstd assumes for the standard library.
  Lean's kernel re-checks every proof step; Verus keeps no proof object.
  With `--threads`, the assumed specifications include those of vstd's
  `spawn` and `join`, which wrap `std::thread`, and of `Arc`.
- The `verus!` macro's erasure of proofs in a cargo build.
- The DIMACS reader `parse_cnf` in `verus/src/cnf.rs`, as in Lean. It also
  rejects literals outside the range of `i32`. In the solver the formula is
  the one its own reader returned.
- Not the certificate readers: the theorems hold for every certificate.

The readers reject numbers above 2^64, and the ESIM checker rejects more
than 62 inputs and tables above 65535. The Lean checkers accept those; the
solver writes none of them.

The ESIM checker evaluates 64 patterns per machine word and keeps up to 64
words per variable, so a gate's operands and masks are loaded once per
4,096 patterns. A gate is evaluated from the algebraic normal form of its
table: seven word operations for a function of two arguments, and
multiplexers on top for three and four. Since the night of 2 December an
AND of two arguments and an XOR of two or of three have loops of their
own, with fewer operations (below). A
first version that visited every
gate once per word took 753 s of CPU on `bwoawm_28_5`, about twice the 357
s the Lean checker takes there on one efficiency core.

The checker sweeps the patterns a block at a time. A block is up to 64
words for each variable, 4,096 patterns. The loop over the blocks calls
four functions: `restore`, `block_inputs`, `block_gates` and
`block_tests`. Since commit 81976a9 it calls the first three at the first
block of a chunk only, and a fifth, `block_next`, at the others (below).
Since 2 December they are marked `#[inline(never)]`. For
the checker of 29 November rustc 1.94.0 inlined all four into `check`, one
function of 1,225 instructions, and the sweep took twice as long: 3.2 s on
`dobdm_14_1` against 1.5 s for the same source with the four attributes,
and 2.0 to 2.4 times as long on the seven certificates timed with both
(the table below). With the sweep divided into two functions and no
attribute it took 3.9 s. So the time depends on what the compiler chooses
to inline, and the attributes fix the choice.

The reason, found on 2 December by disassembling the binaries: as a
function of its own, `block_gates` is compiled with vector instructions,
and inlined it was not. The compiler turns each of its three loops over
the words of a gate, one for each number of arguments, into a NEON loop
that evaluates two words, 128 patterns, an instruction, behind a test at
run time that the words it writes do not overlap the words it reads; the
loop of one word at a time remains for the other case. `block_gates` has
60 vector logic instructions in the checkers of commits f7a7d41 and
1beaf2f, and the whole of `check` had 6 in the checker of 29 November,
none of them in the gate loop. No `asm!` and no intrinsic is involved, and the Verus proof is
of the source, which has one word at a time. The notes of 1 December said
that neither build had vector instructions in the loop. That was wrong.

#### The sweep on threads

`esim_check_rs --threads N FORMULA.cnf CERTIFICATE` sweeps on N threads,
and `--threads 0` takes one thread for each processor the system reports,
14 on this machine. Without the option the sweep runs on the calling
thread through `check`, and no thread is started.

- `sweep_plan` prepares once what the sweep needs: each gate's plan, the
  variables whose words a block writes, and the shape of a block, which is
  its words per variable, the number of blocks and the bits of a word that
  are patterns.
- `signals` makes a thread's signal words: every word of every variable is
  the variable's base word.
- `sweep_blocks(lo, hi)` sweeps the blocks `lo` up to `hi` on the signal
  words it is given, and leaves them fit for the next call. It is verified
  to ensure `range_covered(lo, hi)`: every pattern of those blocks makes
  some test clause false. In what order it takes the blocks, and what it
  evaluates at each, is the next section's subject.
- `chunk_bounds` cuts the blocks into chunks of equal length: about 4,096
  of them until commit 81976a9, and since then as the next section says.
- `worker` is one thread. It takes the number of a chunk from a counter
  that the threads share, sweeps the chunk, and goes on until the counter
  has passed the last chunk. A thread that finds a pattern with no false
  test clause sets a flag that the threads share, and a thread that finds
  the flag set takes no more chunks. Each thread returns a record of the
  chunks it swept.
- `sweep_threads` starts N - 1 threads with vstd's `spawn`, is a worker
  itself, and joins the threads and their records. It answers false when
  a thread found such a pattern or ended in a panic. Then it goes through
  the chunks in order, and a chunk that is in no record it sweeps itself.
  The formula, the certificate, the plan and the chunks' bounds are shared
  through `Arc`s and are not written. The counter and the flag are vstd's
  atomics.
- `check_threads` is `check` with `sweep_threads` for the sweep.

The proof follows the records. `worker` is verified to ensure `done_ok`:
where its record has a chunk, `range_covered` holds of the chunk's blocks.
vstd's `spawn` takes a closure with a postcondition, and `join` returns
the closure's result with that postcondition, so every joined record
carries `done_ok`. The loop over the chunks joins their ranges with
`lemma_range_join`, and `lemma_all_covered` reads the range of all blocks
as every pattern, which is what the soundness lemma of the sequential
check needs. Nothing is proved of what the counter and the flag hold:
their invariant is `true`. They decide which thread sweeps which chunk and
when a thread stops, and the theorem holds whatever they do, because
`sweep_threads` answers true only after it has found each chunk in a
record or swept it. Verus verified the package with `--no-cheating` as
before, 212 obligations where the sequential checker had 193.

Until the evening of 2 December (commit f7a7d41) the blocks were divided
into N ranges fixed before the threads started, one to a thread, and a
thread that found a pattern did not stop the others. What the counter and
the flag change, measured that evening against that checker:

- A rejection ends when the failing pattern is reached. On a formula of 36
  inputs with one model, 14 threads reject the certificate in 0.00 s where
  the model is the first pattern, in 0.61 s where it is a third of the way,
  and in 1.83 s where it is the last. With fixed ranges they took 1.80,
  1.84 and 1.85 s, the time of the whole sweep.
- An accepted certificate takes the same time, within 2% on
  `bwoawm_28_5`, `mdp-32-14-unsat` and `sbdp4_136_2` with 10 and with 14
  threads, and also beside four busy processes. With fixed ranges no thread
  was left behind on an efficiency core: the system moves the threads
  among the cores, and the 14 threads were busy for 13.5 processors' time
  either way. On a system that keeps a thread on its core the counter
  would matter. That was not measured.
- 14 threads do 9.5 times the work of one in the same time on
  `bwoawm_28_5`, and 10 threads 8.7 times: ten performance cores at 0.87
  of the speed of one alone, and four efficiency cores at about 0.2 each.
  More threads cannot give more, so an accepted check gets faster only by
  fewer operations: a form for each kind of gate, or a sweep from block to
  block (below).

What is left open:

- Each thread has signal words of its own, up to 64 for each variable, so
  the memory grows with the threads: `gus-md5-08`, with 69,381 gates, takes
  70 MiB on one thread and 889 MiB on 14. No other certificate of the run
  takes more than 42 MiB on 14 threads.
- vstd's `spawn` ends the process when the system refuses a thread.
- A thread that ends in a panic makes the check answer false, where
  `sweep_threads` could sweep that thread's chunks itself.

Tests of the sweep, in `tools/prototypes/esim_threads/`, all run again on
commit c808440:

- The 22 ESIM examples give the expected verdicts without the option and
  with `--threads` 0, 3 and 14.
- `diff_test.py`: every formula with every certificate of
  `doc/hydra_star_satsuma_solver_examples/` and `proof/Esim/examples/`, 292
  pairs, most of them a certificate offered for another formula. Without
  the option and with 3 and 14 threads, the last output line and the exit
  status are those of the Lean checker on all 876 runs.
- `one_pattern.py`: 102 formulas with exactly one model, at a chosen
  input pattern: the first, the last, those at the ends of words and of
  ranges, and random ones, for 5 to 24 inputs. The certificate offered for
  each must fail at that one pattern, whichever thread has its block. With
  7 unsatisfiable controls and 1, 2, 3, 10, 14 and 64 threads: 654 runs,
  all with the verdict the Lean checker gives.
- `mutants.py`: 35 changes to `verus/src/esim.rs` that Verus must reject.
  After eight of them some pattern is no longer swept, or a record says
  more than its thread did: a thread that records a chunk it failed on or
  sweeps an empty range for it, a record joined without what it says, a
  chunk in no record left unswept, the last chunk left out, a block
  skipped between two chunks, a range that starts a block late, a
  sequential sweep that ends a block early. After ten of them the sweep
  from block to block (the next section) keeps words it must not keep, or
  leaves blocks out: a gate that depends on a changed bit skipped, a
  changed input not written, a step from a block the words do not hold, a
  dependence that leaves out an argument, an input said to depend on no
  bit, a variable that is the output of two gates, a gate that reads its
  own output, an input that is a gate's output, Gray code order on a range
  whose blocks are no power of two in number, and an order that leaves
  blocks out. After seven of them a step's list is wrong, or is read
  where it must not be: a list that leaves out a gate that depends on its
  bit, lists built without the last gate, a list built for another bit
  than its own, the list of one bit read where several bits changed, the
  list of another bit read, no gate evaluated where several bits changed,
  and a step that leaves out the first gate of its list. After the last
  five the loop for a kind of gate computes
  another function than the gate's table: the AND loop without the product
  of the two negations, a gate with no product of its arguments taken for
  an AND, the loop for an XOR of two without its constant, a gate with a
  product of its arguments taken for an XOR, and the loop for an XOR of
  three without its third argument. After five the test clauses mark a
  pattern that no false test clause covers: a positive literal read as
  negative, the last literal of a clause left out, a literal read from the
  row of another variable, the last word of the row left out of a literal,
  and the rows started with every bit set. Verus reports an error on each
  of the 35, in `test_rows` by a loop invariant for the last five. After
  a mutant fails in one function, Verus can also report that
  `lemma_mix_input` or a loop of `inc_plan`, later in the file, went over
  its resource limit; on the source as it is they verify. Nine more
  changes leave the theorem true, and Verus still verifies each. Three make a failed thread go unnoticed: its answer not counted,
  its panic not counted, no request to stop. That shows that the theorem
  does not rest on what the threads tell each other. Five change only the
  time a check takes: no sweep from block to block, the blocks in the
  order of their numbers, no lists of gates, a list that names a gate that
  does not depend on its bit, and every gate from its algebraic normal
  form. The ninth tests only the first half of the test clauses, which can
  only make the checker reject.

Cross-checks against the Lean checkers:

- LINP: 18 inconsistent random linear systems modulo 3, 5 and 7, with 2 to
  4 terms per equation and up to 420 equations, certified by
  `hydra_star_satsuma --linmod-proof linp`. Both checkers accept all 18 and
  agree on 54 tampered copies: a multiplier, a hint or a right-hand side
  changed. Both accept four of the tampered copies, correctly: on two
  systems the refutation is a single equation with all coefficients zero,
  `0 = 1`, whose hints forbid every tuple, so another multiplier or
  right-hand side leaves it a refutation.
- ESIM: the same verdicts on the solver's certificates below.

#### The checker's sweep from block to block

Since the night of 2 December the Rust checker goes from block to block
as the solver's sweep does: it evaluates a gate again only at a block
where an input the gate depends on has changed. All of it is verified,
and `check` and `check_threads` satisfy the condition they had. It came
in four commits: 81976a9, 93bb7ef for the loop for AND gates, c31ecb8 of
3 December for the lists of gates, and c808440 of 5 December for rows of
128 words and the test clauses a row at a time.

- **The inputs.** A variable has `wn` words in a block, 2^`lw` of them with
  `lw` at most 7, so a block is 64 × `wn` patterns. The first 6 + `lw`
  inputs take their patterns inside a block: six inside a word and `lw`
  across the words. Each other input is one bit of the block's number and
  has one value in the whole block. Since commit c808440 `block_lw` gives
  rows of 128 words where a block of them is at most 4 MiB, that is for at
  most 2^12 variables, as in the solver; 64 words up to 2^18 variables, 16
  up to 2^22, one word above, as before. With 128 words, 13 inputs are
  inside a block, and a certificate of 32 inputs has 2^19 blocks. All the
  27 certificates of the run but `gus-md5-08`, with 69,397 variables, have
  rows of 128 words.
- **The plan.** `inc_plan` goes through the certificate once and answers
  whether it is *clean*: every variable is written once, by one input or
  by one gate; no input is a gate's output; and no gate reads the output of
  itself or of a later gate. For a clean certificate it computes `bdep`,
  for each variable the bits of the block's number that the variable
  depends on: its own bit for an input that is such a bit, no bit for an
  input inside the block and for a variable that nothing writes, and for a
  gate's output the bits of the gate's arguments. All 27 ESIM certificates
  of the run are clean. For a certificate that is not, the sweep evaluates
  every gate at every block, as before.
- **The step.** `block_next(b0, b1)` takes the signal words from block
  `b0` to block `b1`, any two blocks. With `d` the bits in which the two
  numbers differ, it writes the words of each input whose bit is in `d`,
  then evaluates, in the gates' order, each gate whose `bdep` has a bit of
  `d`. Every other word it leaves.
- **The lists.** Since commit c31ecb8 the plan has a list of gates for each
  bit of the block's number: the gates whose `bdep` has the bit, in the
  gates' order (`gate_lists`). Where `b0` and `b1` differ in one bit,
  `block_next` evaluates the gates of that bit's list and passes over no
  other gate. In Gray code order every step is such a step. Where the two
  blocks differ in more bits, in a range whose blocks are no power of two
  in number, `block_next_gates` goes through all the gates and tests each
  gate's `bdep`, as every step did before. An entry of a list is a word:
  21,122 entries in the 20 lists of `bwoawm_28_5`, 165 KiB.
- **The order.** `sweep_blocks(lo, hi)` evaluates every gate at the first
  block it takes and goes on with `block_next`. Where the range has 2^j
  blocks it takes block `lo + (l ^ (l >> 1))` as the `l`-th: the Gray code
  of `l`. A block then differs from the one before in one bit, and bit `c`
  of the number changes at one block in 2^(c+1). In the order of the
  numbers bit 0 changes at every block, and when bit `c` changes every bit
  below it changes too. A range of any other length is taken in the order
  of the numbers.
- **The chunks.** A chunk starts with every gate, so `chunk_bounds` makes
  a chunk 64 blocks at least where that leaves 64 chunks: 4,096 chunks
  where there are 2^18 blocks or more, chunks of 64 blocks from 4,096
  blocks, and below that 64 chunks, or chunks of one block where there are
  fewer than 64 blocks. Every chunk then has a power of two of blocks.
  Before, the chunks of a certificate of 28 inputs had 16 blocks. With
  rows of 128 words such a certificate has 2^15 blocks, 512 chunks of 64
  blocks, and one of 32 inputs has 4,096 chunks of 128 blocks.
- **The inputs' order.** Which inputs are inside the block, and which bit
  of the block's number each other input is, decides how many gates a step
  evaluates. `sweep_order` puts the inputs that the most gates depend on
  inside the block, and gives the lowest bits of the block's number to the
  inputs that the fewest gates depend on, as the solver's plan does.
  `esim_check_rs` calls it on the certificate before the check, and
  `--keep-order` leaves the inputs as the certificate has them.
  `sweep_order` is not verified and needs no proof: `check` is verified
  for every certificate, so for the certificate with its inputs in another
  order as well.
- **Loops for AND and XOR gates.** The general evaluation takes a gate's
  word from the algebraic normal form of its table: seven operations for
  two arguments, and more for three and four. An XOR of two arguments is
  two operations, `x ^ y ^ k` with a constant word `k`, and an XOR of
  three is three. An AND of two arguments, each of them and the result as
  it is or negated, is four: `((x ^ p) & (y ^ q)) ^ k`, with the words
  `p`, `q` and `k` all zeros or all ones. That covers OR, NOR, NAND and
  the ANDs with a negated argument. `gate_word` proves each of the three
  equal to the general evaluation, word for word. `gate_row`, the loop
  over a gate's words, is generic in the word function, and `gate_eval`
  gives it one of six closures: the AND, the two XORs, and the general
  evaluation with two, three and four arguments. So each has a loop of its
  own, and the compiler makes a vector loop of each: 89 vector logic
  instructions in each of `block_next`, `block_next_gates` and
  `block_gates`, where there were 72 before the AND loop.
  Of the 123,904 gates in the 27 certificates, 74,694 are such an AND,
  39,234 an XOR of two arguments and 1,523 an XOR of three.
- **The test clauses a row at a time.** Since commit c808440 `test_rows`
  marks, for the whole row of a block, the patterns where some test clause
  is false: for each clause one loop over the row for each literal, into
  a row `fm`, then one loop that joins `fm` into a row `af`. The compiler
  makes vector loops of them, with 12 vector logic instructions.
  `sweep_blocks` makes the two rows once. Before, `any_false_at` went
  through every literal of every test clause for one word at a time, with
  an index check on each load. A profile with the macOS `sample` tool, on
  one thread, gave those tests 10.1% of a check on `sbdp4_136_2`, 8.8% on
  `mdp-32-14-unsat`, 1.7% on `bwoawm_28_5` and 0.6% on
  `mdp-32-12-unsat`; with `test_rows` they take 3.9%, 2.9%, 0.8% and
  0.4%. The rest of a check is `block_next`.

The proof:

- `fin(b, u, j)` is the specification's value of every variable at bit `j`
  of word `u` of block `b`, after all the gates. `same_out(y, m)` says that
  two blocks whose numbers agree on the bits of `m` give variable `y` the
  same value at every place of the block. `inc_ok` says that the
  certificate is clean and that `same_out(y, bdep[y])` holds for every
  variable `y`. `inc_plan` is verified to ensure `inc_ok` when it answers
  that the certificate is clean, by `lemma_same_free`, `lemma_same_input`
  and `lemma_same_gate`, taking the gates in their order. Cleanness is
  what makes a variable's value after all the gates the value its one
  writer gave it (`lemma_free_final`, `lemma_gate_final`): in a
  certificate that is not clean a later gate could write the variable
  again.
- `block_next` keeps the invariant `holds_mix`. On the way from `b0` to
  `b1` an input or a gate's output is *brought over* once the loop has
  passed it. The words of a variable not yet brought over hold its values
  in block `b0`, and all other words hold the values in block `b1`. A
  variable is brought over by writing its words or by leaving them, and
  leaving them is right by `same_out`, because no bit of its `bdep` is in
  `d`. A gate that is evaluated reads arguments that are brought over
  already, by cleanness. At the end every variable is brought over, which
  is `holds_gates` for block `b1`: what `block_tests` requires.
- `sweep_blocks` has the contract it had, `range_covered(lo, hi)`. Its
  loop knows of each block it has taken that every pattern of the block
  makes some test clause false, and `lemma_visit_all` shows that the
  blocks it takes are all the blocks of the range. For the Gray code that
  rests on two lemmas about 64-bit words, which Z3 proves by its theory of
  bit vectors: `lemma_gray_lt`, the code of a number below 2^j is below
  2^j, and `lemma_ungray`, every number below 2^j is the code of a number
  below 2^j, the one that six shifts and XORs compute. Because the
  contract is the same, `worker`, `sweep_threads` and their proof are as
  they were.
- `list_ok(l, d)` says that the list `l` names gates in their order and
  that no gate it does not name has a bit of `d` in its `bdep`: `gap_free`
  for the gates before the first entry, between two entries and after the
  last. `gate_lists` is verified to ensure `list_ok` for the list of each
  bit. In `block_next` the loop over a list keeps `holds_mix` up to the
  gate after the last entry it took. `lemma_mix_skip` brings over the
  gates between two entries by leaving their words, which is right by
  `same_out` as before, and the entry's gate is evaluated. Nothing says
  that a gate in a list depends on the list's bit: to evaluate a gate is
  right at every step, so a gate too many in a list costs time and no
  more.
- `test_rows` is verified to ensure that where bit `j` of `af[t]` is set,
  a test clause is false at bit `j` of word `t`. That is the fact
  `any_false_at` gave for one word, so `block_tests` keeps its proof.
  `lemma_xor_const` gives a bit of `w ^ n` for `n` all zeros or all ones.
  Rows of 128 words needed no new proof: the bounds say 128 where they
  said 64, and `block_lw` ensures at most 2^12 variables for 128 words,
  which keeps the product of the variables and the words in range.
- Verus verifies the package with `--no-cheating`: 280 obligations where
  it had 212 before the sweep from block to block.

Nothing is proved about the time a check takes, or about which
certificates the checker accepts: the theorem is that an accepted
certificate means an unsatisfiable formula.

What each part gives was timed on 2 December, before the commits: builds
of the stages against each other on four certificates, their runs
interleaved, on one thread and with 14 threads. The records are
`blocks_2026-12-02.jsonl` and `and_loop_2026-12-02.jsonl` in
`tools/prototypes/esim_threads/`, each with the sha256 of its builds. The
lists of gates were timed the same way on 3 December, before their commit
(`gate_lists_verified_2026-12-03.jsonl`), and rows of 128 words and the
test rows on 5 December (`rows_2026-12-05.jsonl`). The table has the times on one
thread, in seconds, each the least of two or three runs.

| build | `dobdm_14_1` | `mdp-32-12-unsat` | `bwoawm_28_5` | `sbdp4_136_2` |
|---|---|---|---|---|
| 1: commit 1beaf2f, every gate at every block | 1.60 | 32.2 | 73.4 | 106 |
| 2: build 1 with the loops for AND and XOR gates | 1.72 | 29.1 | 77.6 |  |
| 3: build 2 from block to block, the blocks in the order of their numbers, the inputs in the certificate's order | 0.33 | 20.9 | 25.9 |  |
| 4: build 3 with the inputs reordered | 0.14 | 16.9 | 25.3 | 20.8 |
| 5: build 4 with the blocks in Gray code order | 0.12 | 16.7 | 18.6 | 16.2 |
| 6: build 5 without the three loops | 0.13 | 18.9 | 20.1 | 17.1 |
| 7: build 5 without the AND loop | 0.12 | 16.6 | 18.9 | 16.1 |
| 8: build 7 with chunks of 64 blocks at least, the source of commit 81976a9 | 0.12 | 16.7 | 19.0 | 16.2 |
| 9: build 8 with the AND loop, commit 93bb7ef | | 16.8 | 18.6 | 16.2 |
| 10: build 9 with the lists of gates, commit c31ecb8 | 0.07 | 16.8 | 17.5 | 13.8 |
| 11: build 10 with rows of 128 words | 0.06 | 15.3 | 13.7 | 11.9 |
| 12: build 11 with the test clauses a row at a time, commit c808440 | 0.05 | 15.2 | 13.5 | 11.0 |

The 106 s is from the re-check of that evening (below): `sbdp4_136_2` was
not timed on one thread with builds 1 to 3. The builds were timed in
passes of interleaved runs, each pass with some of the builds. On one
thread a build's times in two passes agree within 0.4%. With 14 threads
they differ by up to 12%. So the ratios below are between runs of one
pass:

- **The loops alone are no speedup** (build 2 against build 1). With every
  gate at every block, `mdp-32-12-unsat`, 858 of whose 953 gates have
  three arguments, takes 0.90 times the time on one thread, and
  `bwoawm_28_5` and `dobdm_14_1`, whose gates all have two, take 1.06 and
  1.07 times the time. With 14 threads `mdp-32-12-unsat` takes 0.90 to
  0.92 times the time, `bwoawm_28_5` 0.99 to 1.06, `sbdp4_136_2` 0.97 to
  1.00, and `dobdm_14_1`, on a time of 0.18 s, 0.86 to 1.04.
- **From block to block** (build 3 against build 2): 5.2 times less time
  on `dobdm_14_1` on one thread, 3.0 on `bwoawm_28_5` and 1.4 on
  `mdp-32-12-unsat`. With 14 threads: 3.1 on `bwoawm_28_5`, 2.5 to 2.6 on
  `sbdp4_136_2` and 1.4 to 1.5 on `mdp-32-12-unsat`.
- **The inputs reordered** (build 4 against build 3, with 14 threads): 2.0
  times less time on `sbdp4_136_2`, 1.6 on `dobdm_14_1`, 1.2 on
  `mdp-32-12-unsat`, and 1.01 to 1.03 on `bwoawm_28_5`.
- **Gray code order** (build 5 against build 4): 1.36 times less time on
  `bwoawm_28_5` on one thread, 1.28 to 1.30 on `sbdp4_136_2`, 1.13 on
  `dobdm_14_1` and 1.01 on `mdp-32-12-unsat`. With 14 threads: 1.31 to
  1.35 on `bwoawm_28_5`, 1.26 to 1.28 on `sbdp4_136_2` and 1.00 to 1.01 on
  `mdp-32-12-unsat`.
- **The three loops, in the sweep from block to block** (build 6 against
  build 5). Without them a check takes 1.05 to 1.13 times as long on one
  thread: 1.08 on `bwoawm_28_5`, 1.12 to 1.13 on `mdp-32-12-unsat`, 1.05
  on `sbdp4_136_2` and on `dobdm_14_1`. With 14 threads it takes 1.07 to
  1.16 times as long on the three long certificates. So the loops that
  gave `bwoawm_28_5` nothing while every gate was evaluated at every block
  give it 8% here. Why was not looked into.
- **The AND loop**, in three comparisons: build 5 against build 7; build 5
  against build 8, whose chunks are the same on these certificates; and
  build 9 against build 8, with `bwobdm_28_56` and `mdp-32-14-unsat`
  besides. On the two multiplier miters, `bwoawm_28_5` and `bwobdm_28_56`,
  the AND loop takes 1.4% to 3.1% off a check on one thread and 2.6% to
  7.1% off a check with 14 threads: a gain in each of the 23 pairs of
  runs. On `mdp-32-12-unsat` and `sbdp4_136_2` a check with the AND loop
  takes 0.1% to 1.5% longer on one thread in 15 of the 16 pairs of runs,
  and 2.9% longer in one. On `mdp-32-14-unsat` it takes 0.1% to 0.2% less
  in each of 3 pairs. With 14 threads these three certificates take 0.97
  to 1.03 times as long with the loop, to either side of 1.
  `mdp-32-12-unsat` has 95 gates of two arguments in 953, so the loop
  hardly runs there; what makes that check longer was not looked into.
  Commit 81976a9 left the AND loop out, on the times of one thread alone,
  and its message says that the loop was within 2% either way on the three
  long certificates. That holds for the least times on one thread, and not
  with 14 threads. The next commit, 93bb7ef, put the loop back: 13 of the
  20 long refutations of the run are multiplier miters.
- **Chunks of 64 blocks at least** (build 8 against build 5, with 14
  threads). A certificate of 28 inputs has 2^16 blocks: 4,096 chunks of 16
  blocks before, 1,024 chunks of 64 blocks now. `dobdm_14_1` and
  `sbdp4_65` take 0.018 to 0.019 s where they took 0.024 to 0.030 s, and
  0.20 s of processor time where they took 0.28 to 0.33 s; the first run
  of build 8, 0.26 s, is left out. A certificate of 30 inputs or more had
  chunks of 64 blocks or more already. On one thread there are no chunks.
- **The lists of gates** (build 10 against build 9). On one thread a
  check takes 1.79 times less time on `dobdm_14_1`, 1.17 to 1.18 on
  `sbdp4_136_2`, 1.05 to 1.06 on `bwoawm_28_5` and 1.02 on
  `mdp-32-14-unsat`. On `mdp-32-12-unsat` it takes 0.3% to 0.7% longer, in
  each of three pairs of runs; why was not looked into. The gain follows
  the share of the gates that a step evaluates (`step_gates.py`): 44 of
  the 1,004 gates of `dobdm_14_1` on average, 232 of the 1,722 of
  `sbdp4_136_2`, 825 of the 2,915 of `bwoawm_28_5`, 534 of the 946 of
  `mdp-32-14-unsat` and 636 of the 953 of `mdp-32-12-unsat`.
  With 14 threads the committed build and the checker of 93bb7ef were run
  in turn on the 20 long refutations, three times (pass 3 of the record).
  A check with the lists takes 1.07 to 1.18 times less time on the 13
  multiplier miters and 1.10 to 1.20 on the four datapath certificates: a
  gain in each of the 51 pairs of runs. On the three parity certificates
  the ratio is 0.96 to 1.05, a gain in 8 of the 9 pairs, and the
  processor time is 0.3% to 4.8% less in all 9.
  A first verified version had the pass over all the gates, for a step of
  several bits, inside `block_next` beside the loop over a list. The
  compiler then put the gate loops into `block_next` twice: 9,948 bytes of
  code where there were 5,568. With the pass in a function of its own
  that is not inlined, `block_next_gates`, `block_next` is 5,652 bytes,
  and a check on one thread takes up to 1.2% less time in 10 of 12 pairs
  of runs on the four long certificates. That is the version committed.
  Before the proof was written the lists were timed with a prototype that
  is not verified (`gate_lists_trial.patch` and
  `gate_lists_2026-12-03.jsonl`, commit b5fdc06). On one thread the
  verified version is as fast as the prototype or faster on each of the
  seven certificates timed with both.
- **Rows of 128 words** (build 11 against build 10). On one thread a
  check takes 1.29 to 1.30 times less time on `bwoawm_28_5`, 1.26 to 1.29
  on `bwobdm_28_56`, 1.15 to 1.17 on `sbdp4_136_2`, 1.10 to 1.12 on
  `mdp-32-12-unsat`, 1.09 to 1.10 on `mdp-32-14-unsat`, and 1.13 to 1.15
  on `dobdm_14_1` and `sbdp4_65`, in each of six pairs of runs (passes 1
  and 2 of the record). With 14 threads it takes 1.18 to 1.32 times less
  time on the two miters, 1.13 to 1.19 on `sbdp4_136_2`, 1.04 to 1.13 on
  the two parity certificates and 1.00 to 1.08 on the two small ones
  (pass 3, on a quiet machine). In the solver rows of 128 words did 1.04
  to 1.10 times the word operations a cycle that rows of 64 did. The
  checker gains more: each gate of a step's list starts a loop of its
  own, and with longer rows each start serves more words.
- **The test clauses a row at a time** (build 12 against build 11). On
  one thread a check takes 1.08 to 1.09 times less time on `sbdp4_136_2`,
  1.06 to 1.07 on `mdp-32-14-unsat`, 1.01 to 1.02 on the two miters, 1.00
  to 1.01 on `mdp-32-12-unsat` and 1.19 to 1.24 on the two small
  certificates (pass 2). With 14 threads the ratios are 1.02 to 1.08,
  1.06 to 1.07, 1.00 to 1.02, 0.99 to 1.05 and 1.00 to 1.08 (pass 3).
  During pass 2 another session of ours ran builds and tests at background
  priority, about two cores, so its runs with 14 threads are not used.
- **Rows of 256 words**, a prototype that is not verified and not kept
  (`rows256_trial.patch`, on the source of commit c808440): 256 words where
  a block of them is at most 8 MiB. On one thread it takes 1.12 to 1.15
  times less time than build 11 on the two miters and 0.99 to 1.09 on the
  others. With 14 threads it takes 1.22 to 1.28 times as long on
  `bwoawm_28_5` and 1.06 to 1.10 on `bwobdm_28_56`: fourteen blocks of
  6 MB do not fit the processor's caches.

One form of the loops was tried and not kept. `gate_row` first took the
gate's form as a value, with one loop for all forms. The compiler then
computed every form for each word and selected one, and the check was
slower than with the general evaluation alone. A loop for each form,
through `gate_row`'s type parameter, is what is there now. Rows of 256
words were tried as well and are not kept (above). Every other part that
was tried is in the checker.

#### Check times

The times below are of the 27 ESIM certificates of the run of
30 November, one check at a time.
`tools/prototypes/esim_threads/recheck.py` made its passes over the
certificates four times on 2 December, once on 3 December and once on
5 December, and each time's records are a file
in `doc/competition/main_2026_scored_star_full2/`:

- `esim_recheck_2026-12-02.jsonl`, in the morning: the Rust checker of
  commit f7a7d41 with `--threads 0`, 14 threads here, the same checker on
  one thread, and the Lean checker of commit f9c61a9 with its 64 tasks on
  all 14 cores, on the certificates as the run kept them, in version 1 of
  the format. For all 27 they took 230 s, 2,047 s and 2,058 s.
- `esim_recheck_v2_2026-12-02.jsonl`, in the evening: the same three
  passes with the Rust checker of commit 1beaf2f and the Lean checker of
  commit 706ced9, on the certificates rewritten in version 2, as in the
  four files after it. The Rust checkers of the morning and of the evening
  evaluate every gate at every block.
- `esim_recheck_blocks_2026-12-02.jsonl`, at night: the Rust checker of
  commit 81976a9, which goes from block to block and has no loop for AND
  gates, with 14 threads, on one thread, and with 14 threads and
  `--keep-order`. For all 27 it took 75 s, 668 s and 105 s.
- `esim_recheck_blocks_and_2026-12-02.jsonl`, at midnight: the same three
  passes with the Rust checker of commit 93bb7ef, which has the loop for
  AND gates. For all 27 it took 74 s, 662 s and 97 s.
- `esim_recheck_lists_2026-12-03.jsonl`, late on 3 December: the same
  three passes with the Rust checker of commit c31ecb8, which has the lists
  of gates. For all 27 it took 68 s, 635 s and 93 s.
- `esim_recheck_rows_2026-12-05.jsonl`, on 5 December: the same three
  passes with the Rust checker of commit c808440, which has rows of 128 words
  and the test clauses a row at a time.

The table and the numbers below are of the second file and the sixth.
All 486 checks of the six files accept. The processor seconds of a pass
with 14 threads or with the Lean checker's tasks mix performance and
efficiency cores. The column of 29 November is the Rust checker of commit
3914904 on one thread, timed the same way that morning on seven of the
certificates (`reference_2026-12-02.jsonl` in the prototype folder). The
load of all other processes was sampled every 20 s beside each pass of the
last five files. In the evening it was under one core in 187 of 207
samples and 3.9 cores at most. In 17 of the evening's samples a build or
a verification of ours was among the three busiest of those processes.
They ran at background priority (`taskpolicy -b`), which keeps a process
on the efficiency cores: 7 of the samples are beside the one-thread check
of `mdp-36-10-unsat`, 10 are spread over 17 minutes of the Lean pass, and
none is in the pass with 14 threads. That one-thread check took 657 s,
and 653 s in the morning; over the 24 checks of 1 s or more, the
evening's one-thread times are 0.999 to 1.015 times the morning's. The
Lean checker's times of the evening are 0.69 to 1.32 times the morning's,
as far apart as its times are from run to run (below), so what the builds
cost the Lean pass cannot be read from them. At night and at midnight no
job of ours ran, and the load was under one core in 41 of 42 samples and
in 40 of 41, and 1.5 cores at most. Late on 3 December it was under one core in 35 of 39 samples and 2.5 cores at most. In 3 of these samples a build or a script of ours was among the three busiest of those processes, at background priority, beside the start of the one-thread pass; none ran beside the passes with 14 threads. On 5 December it was under one core in 26 of 34 samples and 1.8 cores at most. During the one-thread pass a solver run of another session of ours took one core for about two minutes, at the end of the check of `mdp-36-10-unsat`; nothing of ours ran beside the passes with 14 threads.

| instance | inputs | gates: 2, 3, 4 arguments | Rust of 29 November, 1 thread | Rust, every gate at every block, 1 thread | 14 threads | Rust, from block to block, 1 thread | 14 threads: wall | CPU | Lean: wall | CPU | peak memory, MiB: Rust 1 thread / 14 threads / Lean |
|---|---|---|---|---|---|---|---|---|---|---|---|
| dobdm_14_1 | 28 | 1,004, 0, 0 | 3.3 s | 1.61 s | 0.16 s | 0.05 s | 0.01 s | 0.10 s | 1.76 s | 22 s | 4 / 35 / 27 |
| sbdp4_65 | 28 | 950, 0, 0 | 3.1 s | 1.50 s | 0.16 s | 0.05 s | 0.01 s | 0.10 s | 1.53 s | 19.7 s | 3 / 23 / 25 |
| bwoawm_28_5 | 32 | 2,915, 0, 0 | 151 s | 74 s | 9.3 s | 13.6 s | 1.54 s | 21 s | 78 s | 1,016 s | 9 / 78 / 69 |
| bwobdm_28_56 | 32 | 2,467, 0, 0 | 127 s | 63 s | 7.4 s | 12.5 s | 1.42 s | 19.1 s | 50 s | 646 s | 8 / 72 / 59 |
| sbdp4_136_2 | 33 | 1,233, 319, 170 | 232 s | 106 s | 11.8 s | 11.0 s | 1.24 s | 16.9 s | 104 s | 1,336 s | 5 / 39 / 45 |
| mdp-32-12-unsat | 32 | 95, 858, 0 | 76 s | 32 s | 3.3 s | 15.4 s | 1.53 s | 21 s | 27 s | 359 s | 4 / 25 / 27 |
| mdp-32-14-unsat | 33 | 97, 849, 0 | 153 s | 66 s | 7.5 s | 26 s | 2.8 s | 39 s | 54 s | 707 s | 4 / 21 / 28 |
| mdp-36-10-unsat | 36 | 109, 1,105, 0 |  | 657 s | 72 s | 287 s | 34 s | 457 s | 533 s | 6,968 s | 4 / 37 / 34 |
| all 27 | | | | 2,061 s | 238 s | 540 s | 62 s | 833 s | 1,892 s | 24,634 s | |

- **From block to block, on one thread.** The 27 checks take 540 s
  where they took 2,061 s. On the 20 refutations whose solve took 5 s or
  more, a check takes 2.1 to 9.7 times less time, median
  5.4: 2.1 to 2.5 on the three parity instances, 4.9 to 7.3 on the 13
  multiplier miters, and 5.8 to 9.7 on the four datapath instances. The
  estimate made before the work, from the solver's counts in the run, was
  1.5 to 7.2 times fewer gate words on these 20, median 3.5: 1.5 to 1.8 on
  the three parity instances, 3.2 to 4.9 on the multiplier miters, and 7.2
  on three datapath instances. For each 64 patterns of a gate, counting
  every gate at every block, the check takes 0.07 ns of processor time
  on `bwoawm_28_5` where it took 0.38 ns, 0.24 ns on
  `mdp-32-12-unsat` where it took 0.50 ns, and 0.05 ns on
  `sbdp4_136_2` where it took 0.46 ns.
  The column of 29 November shows what the four `#[inline(never)]`
  attributes gave before that (above): with every gate at every block the
  checker of the evening takes 2.0 to 2.4 times less time than the checker
  of 29 November on the seven certificates timed with both.
- **With 14 threads** the 27 checks take 62 s where they took 238 s,
  and 2.1 to 9.5 times less time on those 20, median
  5.8. A check with 14 threads takes 8.3 to 10.0 times
  less time than on one thread, for 1.4 to 1.6 times the
  processor time: four of the threads run on efficiency cores. How the
  time falls with the threads was measured on 1 December with the checker
  of that day, which evaluated every gate at every block: `dobdm_14_1`
  took 1.58, 0.82, 0.42, 0.22, 0.19, 0.18 and 0.18 s with 1, 2, 4, 8, 10,
  12 and 14 threads (`timings_2026-12-01.jsonl`).
- **The inputs' order.** With `--keep-order` and 14 threads the 27 checks
  take 86 s. On those 20 a check takes 1.2 to 3.0 times as
  long as with the inputs reordered, median 1.5: 1.2 to 1.6 on the
  parity instances, 1.2 to 1.8 on the multiplier miters and 1.6 to 3.0 on the
  datapath instances.
- **Against the solve.** A check on one thread takes 0.9 to
  1.2 times its solve on those 20, median 1.1, where it took
  2.1 to 10.4 times, median 5.9. With 14 threads it takes 0.10 to
  0.14 times the solve, median 0.12, where it took 0.22 to
  1.15 times.
- **Against the Lean checker**, which evaluates every gate at every block
  and takes 1,892 s for the 27 on 14 cores, with 24,634 s of processor
  time. On those 20 the Lean checker takes 1.8 to 9.8 times as
  long as the Rust checker on one thread, median 5.7, and
  16 to 88 times as long as the Rust checker with 14
  threads, median 49.
- **The loop for AND gates, on all 27.** The third file and the fourth
  are the same passes without and with the loop, made half an hour apart.
  On one thread the 27 checks take 668 s without the loop and 662 s with
  it. Without it a check takes 1.007 to 1.027 times as long on the 13
  multiplier miters, 0.996 to 1.006 times on the three parity instances
  and 0.991 to 1.027 times on the four datapath instances. With 14
  threads the 27 take 75 s and 74 s, and the three ratios are 1.012 to
  1.091, 0.982 to 1.018 and 0.978 to 1.031. With `--keep-order` and 14
  threads they take 105 s and 97 s, and the ratios are 1.099 to 1.156,
  1.015 to 1.068 and 1.057 to 1.114. The two files are of two passes, so
  these ratios carry the variation from pass to pass, up to 12% with 14
  threads. The loop was kept on the pairs of runs within one pass
  (above).
- **The lists of gates, on all 27.** The fourth file and the fifth are
  the same passes without and with the lists, made a day apart. On one
  thread the 27 checks take 662 s without the lists and 635 s with them.
  Without them a check takes 1.048 to 1.153 times as long on the 13
  multiplier miters, 1.081 to 1.188 times on the four datapath instances
  and 1.001 to 1.029 times on the three parity instances. With 14 threads
  the 27 take 74 s and 68 s, and with `--keep-order` and 14 threads 97 s
  and 93 s. Between two files the times with 14 threads carry the
  variation from pass to pass, so the measure with 14 threads is the
  interleaved runs of the two checkers on the 20 long refutations (above):
  1.07 to 1.18 on the miters, 1.10 to 1.20 on the datapath instances and
  0.96 to 1.05 on the parity instances. Before the proof was written the
  estimate for the 27, from the prototype's times on seven certificates,
  was 1.5% on one thread and 3% with 14 threads. It is 4% and 7%: the
  prototype gave the two multiplier miters it was timed on 0% to 1% on one
  thread, and the verified version gives the 13 miters 5% to 15%.
- **Rows of 128 words and the test rows, on all 27.** The fifth file and
  the sixth are the same passes without and with the two changes, made
  two days apart. On one thread the 27 checks take 635 s before and
  540 s after. Before, a check takes 1.271 to 1.310 times as long on the 13
  multiplier miters, 1.240 to 1.280 times on the four datapath instances and
  1.092 to 1.154 times on the three parity instances. With 14 threads the 27
  take 68 s and 62 s, with ratios of 1.147 to 1.224, 1.114 to 1.185 and
  1.049 to 1.099; with `--keep-order` and 14 threads 93 s and 86 s, with
  ratios of 1.035 to 1.311, 1.029 to 1.278 and 0.980 to 1.073. The ratios with 14 threads
  carry the variation between two passes; the interleaved runs of
  `rows_2026-12-05.jsonl` (above) are the measure for them.
- **Memory.** The peak is 3 to 75 MiB on one thread and 21 to
  865 MiB with 14 threads, the largest for `gus-md5-08` with its
  69,381 gates. That certificate's peak with 14 threads varies from run to
  run: 785 to 1,006 MiB in the 8 passes with 14 threads of the last
  four files. The words for `bdep`, one for each variable, the lists of
  gates and two rows for the test clauses are the only additions since the
  sweep on threads. The rows of 128 words double a thread's signal words
  for the other 26 certificates: the next largest peak with 14 threads is
  93 MiB, for `marijn-philips`.
- The Lean checker's time varies from run to run, and the Rust checker's
  varies little. Over five runs on 1 and 2 December, with the checkers of
  the morning, the Lean checker took 50.6 to 71.7 s on `bwobdm_28_56` and
  39.1 to 56.8 s on `mdp-32-14-unsat`, and 408 s and 566 s on
  `mdp-36-10-unsat` in two. The Rust checker with 14 threads took 6.9 to
  7.5 s and 6.9 to 7.6 s over five runs on the first two, and 73.1 s and
  72.1 s on the third; on one thread its times of the two days agree
  within 2% (`repeats_2026-12-02.jsonl`). What makes the Lean checker's
  time vary was not looked into.

What is left for the Rust checker, with estimates from measurements already
made:

- The test clauses by level, as the solver keeps them: a clause tested
  again only at a step that changes a bit it depends on.
  `test_levels.py` counts the bits. On the multiplier miters every test
  clause depends on every bit, so nothing is saved. On `mdp-32-14-unsat`
  47% of the test literals a step would be left out and on `sbdp4_136_2`
  10%, and the tests take 2.9% and 3.9% of those checks: at most about
  1.4% and 0.4% to gain. Not built.
- Rows of 256 words on one thread. The prototype above takes 1.12 to
  1.15 times less time on the miters on one thread and loses up to 1.28
  times with 14 threads. `block_lw` would choose the length by the number
  of threads.
- With the test clauses by level the solver's sweep is ahead of the checker's: a check
  on one thread takes 0.9 to 1.2 times its solve on the 20
  long refutations, median 1.1.
- Wider vectors. NEON has 128 bits. On a processor with AVX2 or AVX-512
  the compiler could evaluate four or eight words an instruction from the
  same source, if the checker is built for that processor. This was not
  measured: there is no such machine here.
- A NEON loop written by hand, eight words an iteration, was 3% to 18%
  faster than the compiler's in the solver's measurements. It needs
  intrinsics, which are unsafe code and have no specification in vstd.
- The Lean checker still evaluates every gate at every block: 1,892 s for
  the 27 certificates on 14 cores. A sweep from block to block there needs
  the same three facts proved in Lean: a clean certificate gives a
  variable the same values in two blocks that agree on the bits the
  variable depends on, a step leaves every word with the new block's
  value, and the order takes every block.

## A parser fault found on the way

`sat` read the old SATLIB end marker, a line `%` followed by a line `0`, as
an empty clause, and answered UNSAT on satisfiable files that carry it.
Competition files do not. A `%` line now ends the formula in `sat` and in
the four other DIMACS readers of this repository, with a test.

## Files

| path | what |
|---|---|
| `src/hydra_star/mod.rs` | the switchboard and the order of the new tactics |
| `src/hydra_star/profile.rs` | the one-pass profile and the predicates |
| `src/hydra_star/linmod.rs` | the linmod tactic |
| `src/hydra_star/linp.rs` | the LINP certificate: writer, reader, the solver's own check |
| `src/hydra_star/linmod_pbp.rs` | linmod's refutations as VeriPB proofs |
| `src/parity_pbp.rs` | the XOR stage's VeriPB proofs, now with unit clauses; since 24 December its XORs in the order of their first clauses |
| `src/xor_gauss.rs` | the XOR stage; since 23 December `implied_xors4`, the XORs on four variables that clauses on three of them imply; since 24 December its XORs in the order of their first clauses and the rows of its elimination in a fixed scrambled order |
| `src/cook_pbp.rs` | the Cook prover; since 23 December the shape `GraphPigeonhole`, a pigeonhole with missing edges |
| `tests/implied_xor_and_graph_pigeonhole.rs` | the two recognisers of 23 December from the command line to veripb's verdict, and their runs on random formulas |
| `doc/competition/recognisers_2026-12-23/` | the run of the two tactics before and after 23 December on both lists: `ab.py`, the proof check `check.py`, the tables `report.py` and `gains.py`, the run without proofs `noproof.py`, the proofs and models of the answers that both builds give `recheck.py`, the repeated timings `remeasure.py`, the instruction counts `instructions.py`, the instances with every tactic on `targets.py`, the wrong versions for the tests `wrong_versions.sh`, the records |
| `doc/competition/hash_tables_2026-12-24/` | the order of the XORs and the cost of hashing, 24 December: `measure.py` (runs with the instructions executed, proofs and models checked), `select_instances.py`, the probe builds `patch_probe.py` and `fx_patch.py`, `report.py`, `profile.sh` and `profile_report.py`, the tests against wrong orders `wrong_orders.sh`, the run scripts and the records |
| `src/hydra_star/sim.rs` | the sim tactic and the ESIM certificate it writes |
| `src/hydra_star/sim_gpu.rs` | the sim tactic's sweep on the GPU (`--sim-gpu`, macOS): the Metal calls and the two kernels |
| `src/bin/hydra_star_satsuma.rs` | the executable |
| `proof/SatCert/` | formulas, unsatisfiability and the DIMACS reader, shared by the checkers |
| `proof/Linp/` | the LINP checker in Lean, its soundness proof, examples |
| `proof/Esim/` | the ESIM checker in Lean, its soundness proof, examples |
| `verus/src/cnf.rs` | formulas and unsatisfiability in Verus, and the DIMACS reader of the Rust checkers |
| `verus/src/linp.rs`, `verus/src/esim.rs` | the LINP and ESIM checkers in Rust, verified with Verus; the solver calls them |
| `verus/src/bin/` | the command-line checkers `linp_check_rs` and `esim_check_rs` |
| `verus/build.sh` | verifies the package with `--no-cheating` and builds the binaries into `verus/target/release/` |
| `tools/prototypes/esim_threads/` | the tests of the Rust ESIM checker's sweep, on threads and from block to block, `recheck.py`, which checks a run's ESIM certificates again one at a time, and the timings of 1 and 2 December |
| `tools/prototypes/simab/` | the sim tactic alone on a formula, its times and counts; `SIMAB_GPU` sweeps on the GPU; `gpu_2026-12-06/`, the GPU timings of 6 December |
| `tools/gbd/star_scan.py` | tactics-only scan of a benchmark list with independent checks |
| `tools/gbd/run_benchmark.py`, `duo.py` | the benchmark harness and the paired scheduler: they know the backend `hydra_star_satsuma` and check `linp` and `esim` proofs with the Lean checkers |
| `tools/prototypes/linp2pbp.py` | LINP to VeriPB |
| `tools/prototypes/linp_vs_pbp/` | the cost of checking LINP against VeriPB, and the run of 5 December |

## Next

1. The sweep's budget. Since 6 December the limit is 1.25e9 word
   operations a thread for each second of the time limit, half the time
   limit at the slowest rate of the run of 30 November, and one thread
   sweeps the two `quad_res` circuits in 1,225 s and 2,733 s (the section
   on the work limit). Still open:
   - The sweep runs before the engine, so a long sweep delays an answer
     the engine would give at once, as on `simon-r20-0` and `simon-r22-1`
     (27 and 16 s against 0.3 s). A short run of the engine before a long
     sweep, or the engine first for the time the sweep leaves, would keep
     both.
   - The count weighs every gate the same, and a table gate costs more:
     the `quad_res` sweeps do 2.0e9 and 2.1e9 word operations a second
     against the 2.5e9 that sets the limit. A cost for each kind of gate would make the
     limit a better estimate of time.
   - A certificate's check by the Rust checker takes 0.9 to 1.2 times the
     solve on one thread since 5 December, so a sweep at the limit is
     checked well within the competition's 45,000 s. It took 2.1 to 10.4
     times before, and at 10 times a sweep of 5,000 s is checked in more
     than that. The Lean checker took 2,886 s and 7,165 s on the two
     `quad_res` certificates with 14 cores, but 37,853 s and 94,101 s of
     processor time: on one core the second would be over 45,000 s.
2. The sweep's loops with NEON intrinsics. A loop of eight words an
   iteration with bit selection for table gates makes the sweep 1% to 25%
   faster on performance cores, 8% to 10% on the multiplier miters
   (`tools/prototypes/simab/neon_trial.patch`, measured above). It is not
   in the solver. To decide: whether that is worth `unsafe` code for one
   architecture in the tactic. Adopting it needs the patch, a test that
   runs both forms of the loop on the same blocks, and the 52 sweeps again.
3. The order of the outer inputs is chosen for the cost of a block. For a
   satisfiable circuit the order also decides where the model is met: the
   22 models of the scored list are met after 40% of the patterns on
   average, and one after 98.5%.
4. The Lean checker's sweep still evaluates every gate under every
   pattern: 78 s on `bwoawm_28_5` with its 64 tasks on 14 cores. The Rust
   checker goes from block to block since 2 December, 14 s there on one
   thread and 1.5 s on 14. On the two `quad_res` certificates the Lean
   checker takes 2,886 s and 7,165 s, the Rust checker with 14 threads
   134 s and 303 s. What its sweep still lacks against the
   solver's is listed under the check times above.
5. Decoding for the syndrome-decoding instances, whose parities are encoded
   with sorting networks.
6. A proof that the DIMACS reader returns only clauses of the file, to take
   it out of the trusted part.
7. ESIM for the competition: the format's description, its two checkers,
   their soundness proofs and examples, for the organizers. LINP is not
   needed there since 5 December (967517b): linmod writes a VeriPB proof
   for every refutation, and LINP only with `--linmod-proof linp`.
8. The GPU sweep, if `--sim-gpu` is used: compile the kernel while the
   CPU starts the sweep; a cost for each kind of gate in the GPU's work
   limit; keep the interpreted kernel for the tests or remove it.
9. The two recognisers of 23 December. Still open:
   - The two searches cost 8% to 15% more instructions on `TT7F-34` and
     `EDP3`, formulas on which the two tactics find nothing. To decide:
     whether that is worth a faster search.
   - The limits of the two rules (the section on the recognisers): four
     variables, and a count over all the pigeons.
10. The time before the engine, from the measurements of 24 December:
   - The XOR stage's elimination takes an estimated 7 to 11 s of processor
     time on each of 40 instances and answers nothing there. Its work
     changes by a factor of up to 5 with the order of its rows. Not tried:
     a pivot rule that takes the row with the fewest variables, and rows
     that are lists of variables in place of bit sets.
   - The system's allocator takes 22% to 50% of the samples before the
     engine on four instances, more than hashing.
   - Both are in the 0.09% of a run that passes before the engine.
   - Whether the certificates of linmod and sim change from run to run is
     not checked.

Verus is installed on this machine since 29 November, and the Rust
checkers in `verus/` are verified with it. Aeneas and Charon are not
installed.

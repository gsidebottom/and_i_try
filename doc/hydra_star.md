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
                   [--sim-threads N] [--sim-max-inputs N]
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
`sat`'s pipeline and are unchanged apart from their switches. The last two
are in `src/hydra_star/` and run first.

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
  fails.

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

At-most-one clauses may be present and are not needed for either answer. The
VeriPB proof needs them; where they are missing the solver says so and writes
LINP.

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
- Unit clauses and clauses in no gate, of any length, are constraints.
- The sweep may cost up to 10^12 word operations on one thread at a
  5000 s limit: 3 to 7 minutes at the rates of the run of 30 November on
  performance cores. A circuit that needs more is left to the engine. The
  count is the sweep's own: the gates and constraints it evaluates at each
  block.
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
instead of handing the formula to the engine. `--no-sim-unsat` switches the
answer off.

The default is one thread, because the competition counts CPU time.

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
  order and the gates in the orientation's order. The checkers evaluate
  every gate under every pattern, as before.

The work limit counts the same way since that day. It is on the word
operations of the sweep as it is made, the gates and constraints evaluated
at each block, and no longer on every gate at every block. It is still
10^12 a thread at a 5000 s time limit. `mdp-36-10-unsat`, 36 inputs, is
7.9e11 by the sweep's count and 1.3e12 by the other, so one thread now
sweeps it. The two `quad_res` circuits of the scored list are 2.5e12 and
5.8e12 and are still left to the engine. The log line of a circuit over
the limit gives its count and the limit.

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

`src/hydra_star/linmod_pbp.rs` writes the refutation as a VeriPB proof when
the variables' at-most-one clauses are in the formula. It follows Gocht and
Nordström's parity proofs with p in place of 2. For an equation with integer
form S it introduces by reification the unary digits of (S - b) / p and a
literal z that says `S - p * digits = b`, derives the unit clause z by cases
over the tuples with one reverse-unit-propagation step a case, and closes by
summing the multiplied equalities and dividing by p.

VeriPB 3.0.2 verifies the solver's proofs on every inconsistent system
tried: moduli 3, 5 and 7, up to 2,000 variables and 409 equations in the
refutation. For that largest one the proof is 457 KB and takes 0.84 s to
check, against 39 KB and 0.04 s for the LINP certificate.

`tools/prototypes/linp2pbp.py` is the same construction as a standalone
translator from a LINP certificate to a VeriPB proof.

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

What the compiler has after the macro, seen on 2 December with rustc
1.94.0: in `verus/`, `cargo rustc --release --lib --target-dir DIR --
--emit=mir` writes the body of every function the crate compiles to
`DIR/release/deps/certcheck-*.mir`. A directory of its own keeps the build
away from the checkers' binaries in `verus/target/`. All 56 executable functions of
the library (`verus/src/*.rs`) are there, and none of its 84 specification
functions and 50 proof functions. No line names a lemma, `unsatisfiable`,
`cnf_view`, `range_covered` or `done_ok`. The ghost types in the bodies
are the `Ghost<u64>` of one parameter of `gate_word`, and the invariant
and the permissions of the two atomics of `sweep_threads`; none holds
data. The 106 run-time checks in the bodies are rustc's own: 101 on an
index and 5 on a divisor.

```bash
sh verus/build.sh
```

The script verifies the package with `--no-cheating`, which makes Verus
reject `assume`, `admit`, `external_body` and assumed specifications
anywhere in the verified code: 212 obligations in 3 s. Verification needs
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
version 2 only.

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
table: six word operations for a function of two arguments, and
multiplexers on top for three and four. A first version that visited every
gate once per word took 753 s of CPU on `bwoawm_28_5`, about twice the 357
s the Lean checker takes there on one efficiency core.

The checker sweeps the patterns a block at a time. A block is up to 64
words for each variable, 4,096 patterns. The loop over the blocks calls
four functions: `restore`, `block_inputs`, `block_gates` and
`block_tests`. Since 2 December they are marked `#[inline(never)]`. For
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
60 vector logic instructions in the checkers since commit f7a7d41, and the
whole of `check` had 6 in the checker of 29 November, none of them in the
gate loop. No `asm!` and no intrinsic is involved, and the Verus proof is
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
  some test clause false.
- `chunk_bounds` cuts the blocks into chunks of equal length, about 4,096
  of them.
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
record or swept it. Verus verifies the package with `--no-cheating` as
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

Tests of the threaded sweep, in `tools/prototypes/esim_threads/`:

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
- `mutants.py`: eight changes to `verus/src/esim.rs` after which some
  pattern is no longer swept, or a record says more than its thread did: a
  thread that records a chunk it failed on or sweeps an empty range for
  it, a record joined without what it says, a chunk in no record left
  unswept, the last chunk left out, a block skipped between two chunks, a
  range that starts a block late, a sequential sweep that ends a block
  early. Verus reports an error on each. Three more changes make a failed
  thread go unnoticed: its answer not counted, its panic not counted, no
  request to stop. Verus still verifies each of the three, which shows
  that the theorem does not rest on what the threads tell each other.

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

The times below are of 2 December, on the 27 ESIM certificates of the run
of 30 November. `tools/prototypes/esim_threads/recheck.py` ran one check
at a time, in three passes over the certificates: the Rust checker with
`--threads 0`, 14 threads here; the Rust checker on one thread; and the
Lean checker with its 64 tasks on all 14 cores. The processor seconds of
the first and the last mix performance and efficiency cores. All 81 checks
accept. The records are `esim_recheck_2026-12-02.jsonl` in
`doc/competition/main_2026_scored_star_full2/`. The column of 29 November
is the Rust checker of commit 3914904 on one thread, timed the same way
after the passes on seven of the certificates
(`reference_2026-12-02.jsonl` in the prototype folder). The machine ran no
other job of ours. Its user's applications and the system's services took
under one core in 95% of the samples of the processor load, taken every
20 s from the second pass on, and up to three cores in the others.

| instance | inputs | gates: 2, 3, 4 arguments | Rust of 29 November, 1 thread | Rust, 1 thread | Rust, 14 threads: wall | CPU | Lean: wall | CPU | peak memory, MiB: Rust 1 thread / 14 threads / Lean |
|---|---|---|---|---|---|---|---|---|---|
| dobdm_14_1 | 28 | 1,004, 0, 0 | 3.3 s | 1.60 s | 0.17 s | 2.2 s | 1.81 s | 24 s | 3 / 18 / 27 |
| sbdp4_65 | 28 | 950, 0, 0 | 3.1 s | 1.50 s | 0.18 s | 2.3 s | 1.53 s | 19.8 s | 3 / 12 / 26 |
| bwoawm_28_5 | 32 | 2,915, 0, 0 | 151 s | 73 s | 8.5 s | 114 s | 85 s | 1,123 s | 5 / 37 / 67 |
| bwobdm_28_56 | 32 | 2,467, 0, 0 | 127 s | 63 s | 7.2 s | 96 s | 51 s | 663 s | 4 / 41 / 58 |
| sbdp4_136_2 | 33 | 1,233, 319, 170 | 232 s | 105 s | 11.3 s | 154 s | 104 s | 1,378 s | 4 / 22 / 46 |
| mdp-32-12-unsat | 32 | 95, 858, 0 | 76 s | 32 s | 3.5 s | 47 s | 28 s | 364 s | 3 / 13 / 27 |
| mdp-32-14-unsat | 33 | 97, 849, 0 | 153 s | 66 s | 7.2 s | 97 s | 55 s | 726 s | 3 / 13 / 28 |
| mdp-36-10-unsat | 36 | 109, 1,105, 0 |  | 653 s | 72 s | 973 s | 566 s | 7,449 s | 3 / 21 / 33 |
| all 27 | | | | 2,047 s | 230 s | 3,095 s | 2,058 s | 27,138 s | |

- On one thread the checker takes 2.0 to 2.4 times less time than the one
  of 29 November: 0.38 ns for each 64 patterns of a gate of two arguments
  where it took 0.77 ns. For all 27 certificates it takes 2,047 s. The
  Lean checker takes 2,058 s on 14 cores, with 13 times the processor
  time.
- With 14 threads the checker takes 8.1 to 9.4 times less time than on one
  thread, on the 20 certificates whose solve took 5 s or more, for 1.4 to
  1.7 times the processor time: four of the threads run on efficiency
  cores. On `dobdm_14_1` it took 1.58, 0.82, 0.42, 0.22, 0.19, 0.18 and
  0.18 s with 1, 2, 4, 8, 10, 12 and 14 threads
  (`timings_2026-12-01.jsonl`, the same source before it was in `verus/`).
- With 14 threads the checker takes 7.0 to 11.3 times less time than the
  Lean checker on those 20 certificates.
- The Lean checker's time varies from run to run, and the Rust checker's
  varies little. Over five runs on 1 and 2 December, the Lean checker took
  50.6 to 71.7 s on `bwobdm_28_56` and 39.1 to 56.8 s on
  `mdp-32-14-unsat`, and 408 s and 566 s on `mdp-36-10-unsat` in two. The
  Rust checker with 14 threads took 6.9 to 7.5 s and 6.9 to 7.6 s over
  five runs on the first two, and 73.1 s and 72.1 s on the third; on one
  thread its times of the two days agree within 2%. What makes the Lean
  checker's time vary was not looked into. With the least time measured
  for the Lean checker on a certificate and the largest for the Rust
  checker with 14 threads, the Rust checker is 5.2 to 11.3 times faster
  on those 20 (`repeats_2026-12-02.jsonl`).

What is left for the Rust checker, with estimates from measurements already
made:

- A form for each kind of gate. The checker evaluates every gate of two
  arguments through its four masks, seven operations a word, where an AND
  or an XOR needs two to four. The solver's loops, which decode those
  gates and which the compiler also vectorizes, evaluate 5.1e9 gate words a
  second on `bwmdm_28_2` at 64 words a row, 3.6e9 on `mdp-32-12-unsat` and
  3.8e9 on `sbdp4_136_2` (`tools/prototypes/simbench`, 30 November). The
  checker does 2.6e9, 2.0e9 and 2.2e9 on one thread: 1.7 to 2.0 times
  fewer. Each form needs a proof of the kind `gate_word` has.
- A sweep from block to block, as the solver's. By the solver's counts in
  the run it evaluates 1.5 to 7.2 times fewer gate words than every gate at
  every block on the 20 long refutations, median 3.5: 1.5 to 1.8 on the
  three parity instances, 3.2 to 4.9 on the multiplier miters, and 7.2 on
  three datapath instances. It needs a proof that a gate's words do not
  change when no input it depends on does.
- Both together would bring a check near its solve, which does both: a
  check on one thread takes 2.1 to 10.3 times its solve now, median 5.9.
- Wider vectors. NEON has 128 bits. On a processor with AVX2 or AVX-512
  the compiler could evaluate four or eight words an instruction from the
  same source, if the checker is built for that processor. This was not
  measured: there is no such machine here.
- A NEON loop written by hand, eight words an iteration, was 3% to 18%
  faster than the compiler's in the solver's measurements. It needs
  intrinsics, which are unsafe code and have no specification in vstd.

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
| `src/parity_pbp.rs` | the XOR stage's VeriPB proofs, now with unit clauses |
| `src/hydra_star/sim.rs` | the sim tactic and the ESIM certificate it writes |
| `src/bin/hydra_star_satsuma.rs` | the executable |
| `proof/SatCert/` | formulas, unsatisfiability and the DIMACS reader, shared by the checkers |
| `proof/Linp/` | the LINP checker in Lean, its soundness proof, examples |
| `proof/Esim/` | the ESIM checker in Lean, its soundness proof, examples |
| `verus/src/cnf.rs` | formulas and unsatisfiability in Verus, and the DIMACS reader of the Rust checkers |
| `verus/src/linp.rs`, `verus/src/esim.rs` | the LINP and ESIM checkers in Rust, verified with Verus; the solver calls them |
| `verus/src/bin/` | the command-line checkers `linp_check_rs` and `esim_check_rs` |
| `verus/build.sh` | verifies the package with `--no-cheating` and builds the binaries into `verus/target/release/` |
| `tools/prototypes/esim_threads/` | the tests of the Rust ESIM checker's sweep on threads, `recheck.py`, which checks a run's ESIM certificates again one at a time, and the timings of 1 and 2 December |
| `tools/gbd/star_scan.py` | tactics-only scan of a benchmark list with independent checks |
| `tools/gbd/run_benchmark.py`, `duo.py` | the benchmark harness and the paired scheduler: they know the backend `hydra_star_satsuma` and check `linp` and `esim` proofs with the Lean checkers |
| `tools/prototypes/linp2pbp.py` | LINP to VeriPB |

## Next

1. The sweep's budget. The limit is 10^12 word operations a thread,
   counted as the sweep is made, 3 to 7 minutes on a performance core.
   The two `quad_res` circuits of the scored list, 2.5e12 and 5.8e12, are
   over it on one thread. How high the limit is remains a choice of
   policy: where the engine has little chance, a sweep that takes most of
   the time limit is still the better bet, and a certificate's check
   costs every gate under every pattern.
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
4. The checkers' sweeps still evaluate every gate under every pattern: 73 s
   for the Rust one on `bwoawm_28_5` on one thread, 8.5 s on 14. Going from
   block to block there needs a proof that a gate's words do not change
   when no input it depends on does.
5. Decoding for the syndrome-decoding instances, whose parities are encoded
   with sorting networks.
6. A proof that the DIMACS reader returns only clauses of the file, to take
   it out of the trusted part.
7. LINP and ESIM for the competition: each format's description, checker,
   soundness proof and examples, for the organizers.

Verus is installed on this machine since 29 November, and the Rust
checkers in `verus/` are verified with it. Aeneas and Charon are not
installed.

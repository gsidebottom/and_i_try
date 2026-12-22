# Tactix on the instances hydra_star_satsuma leaves open (pilot, 2026-12-21)

Question: is Tactix a stronger engine than satsuma-iter with kissat under our tactics?
This pilot measures the first half of the answer: which of the 77 instances of the
scored 2026 main-track list that `hydra_star_satsuma` leaves open at 5000 s does Tactix
decide at the same limit. The other 323 instances are not run yet.

State on 2026-12-22 07:07: Tactix is built and passes a smoke test. The pilot's runner
has waited for a quiet machine since 2026-12-21 22:32 and has started no run. In its
1,019 samples, 30 s apart, the other processes' CPU use was 209% of one core at the
lowest and 1,332% at the median; the runner starts under 150%. It gives up after 72
hours of waiting. No pilot result exists yet. `./run_pilot.sh status` prints the state.

## What is measured

- Solver: Tactix, arXiv 2610.24369, `https://github.com/ai-ar-research/Tactix`, MIT.
  Version: the release tag `v0.2.1`, commit `f0fed5670cafc58147f8e13c0c66db9c503bdbea`
  of 2026-11-11, the latest release. The paper measured commit `0f7c10174faa`
  (tag `v0.1.0-0f7c10174`, 2026-10-10). The head of `main` on 2026-12-21 was `037ca2d6`,
  233 commits after the tag, unreleased.
- Build: `cmake --preset release` and `cmake --build --preset release --target tactix`,
  that is `-O3` and Release, with Apple clang 21.0.0 and CMake 4.5.1 on macOS 26.7.3,
  Apple M4 Pro. The clone is `/Users/greg/projects/Tactix`. The measured binary is a copy,
  `runs/tactix_pilot_2026-12-21/bin/tactix-v0.2.1-f0fed5670` under
  `/Users/greg/projects/sat_benchmarks`, sha256
  `3119569b0d20794c3e3fd23553664491262c98b95458518002029c9224e29065`, `--version` 0.2.1.
- Command of one run: `tactix INSTANCE.cnf.xz PROOF`, default options, one thread. The
  proof file is on because our own runs had one. Tactix has no time limit of its own.
- Limit: 5000 CPU seconds of the solver process, ten runs at a time, as in the run
  `main_2026_scored_star_full2` whose time-outs define the list.
- Instances: `instances.jsonl`, 77 lines: the 79 time-outs of `hydra_star_satsuma` in
  `../main_2026_scored_star_full2/results.jsonl` less the two `quad_res` instances that
  the sim tactic decides since 2026-12-06. satsuma alone also times out on all 77. The
  index gives the answer of 26 of them: 19 SAT, 7 UNSAT.

## How answers are checked

- SAT: `modelcheck` (`modelcheck.rs`, written here, not Tactix's own script) reads the
  model from the solver's output and tests every clause. Its own test: a right model, the
  same through `.xz`, a wrong model, a partial model, an output that is not SAT and a
  formula with a clause missing give OK, OK, FAILS, FAILS, unreadable, unreadable.
- A result is compared with the answer in the index where the index has one
  (`mismatch` in the records).
- UNSAT: Tactix writes a binary DSR proof by default. On all four UNSAT instances of the
  smoke test it names the route `dsr-trestle`, whose checkers, dsr-trim and Trestle, are
  not on this machine. Its checker setup script targets Linux x86-64 and was not run.
  With `--pbp` Tactix writes a pseudo-Boolean proof of version 3.0, and VeriPB 3.0.2,
  which is on this machine, accepts it (the four instances below; `checkproofs.py`). So
  an UNSAT answer of the pilot is to be run again with `--pbp` and checked with VeriPB.
  On the smoke test a proof took 3 times its solve to check and held about 6 MB for each
  second of the solve, so a refutation found near the limit may be too large to check.
  CakePB, the formally verified checker behind VeriPB in Tactix's route, is not on this
  machine. VeriPB's line on an accepted proof is `s VERIFIED UNSATISFIABLE`; VeriPB
  itself is not formally verified.

## Smoke test (2026-12-21, under heavy load from other sessions, so no timing claim)

Seven small instances of the scored list with known answers, proof file on. The four
DSR proofs of the default mode name the route `dsr-trestle` and were not checked; the
same four instances run again with `--pbp` give the same answers and the checks below:

| instance | known | Tactix | CPU s | check |
|---|---|---|---|---|
| ak128modbtbg2msisc | SAT | SAT | 0.8 | model satisfies all 968,713 clauses |
| Medium-result_b10.af_252 | SAT | SAT | 2.0 | model satisfies all 5,721,464 clauses |
| as-p31-l12-o9-56 | SAT | SAT | 31.1 | model satisfies all 122,177 clauses |
| chnl-040x041 | UNSAT | UNSAT | 0.3 | with `--pbp`: VeriPB 3.0.2 accepts the proof in 0.9 s |
| DSC125.9.25 | UNSAT | UNSAT | 0.3 | with `--pbp`: VeriPB 3.0.2 accepts the proof in 1.7 s |
| rpoc_xits_09_UNSAT | UNSAT | UNSAT | 7.0 | with `--pbp`: VeriPB 3.0.2 accepts the proof in 22.0 s |
| vdwb_k5_n260 | UNSAT | UNSAT | 17.9 | with `--pbp`: VeriPB 3.0.2 accepts the proof in 54.5 s |

satsuma's times on the same seven in the full run, on a quiet machine: 1.3, 27.0, 10.7,
0.3, 0.4, 6.0 and 17.5 s. The two sets of times are not comparable: the smoke test ran
while other processes used about 13 of the 14 cores.

## The runner and the shared machine

`pilot.py` (its header says how it works) starts no solver before the other processes
of the machine have used under 150% of one core for five minutes. While it runs it stops
launching when they use over 300% for two minutes, records the other processes' CPU use
during every run, marks a result `contended` when a tenth of its samples were over 300%,
and runs a contended time-out once more at the end. Tested on the smoke instances: it
starts after a quiet minute; it starts nothing and gives up when the machine is never
quiet; it stops and resumes launching under load.

Run directory: `/Users/greg/projects/sat_benchmarks/runs/tactix_pilot_2026-12-21/pass1`
(`results.jsonl`, `out/`, `proofs/`, `load.log`, `events.log`, `launches.txt`).

## To do when the pilot has run

1. Each UNSAT: run again with `--pbp`, check with VeriPB 3.0.2, record the verdict and
   the times.
2. Write the report: how many of the 77 Tactix decides, which, their times, what was
   checked and what was not, and which results were measured under load.
3. Ask before the other 323 instances, about ten more hours of all performance cores.

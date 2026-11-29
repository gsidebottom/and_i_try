# Erratum: our "official 2026" benchmark list is not the list the competition scored

2026-11-27. Raised by an external review of the hydra_satsuma claims and
verified here the same day. **The 400-benchmark list this repository calls
the official SAT Competition 2026 main-track set
(`tools/gbd/sc2026_selected_benchmarks.csv`,
`sat_benchmarks/main_track_2026_official.jsonl`, every report named
`competition-benchmark_main_track_2026_official_*`) is not the set the 2026
main track was scored on.** It is the selection file inside the organizers'
benchmark-compilation-script tarball of 13 March 2026, which they produced
to test the selection script on the previous year's submissions.

## What was checked

| check | result |
|---|---|
| SHA-256 of `tools/gbd/sc2026_selected_benchmarks.csv` | `d439903fe23482ec848e5223fa1865f8e29c12b065e655e2297d669afe50948d`, the tarball's file |
| our index | 400 rows, 391 distinct hashes, 9 hashes twice |
| organizers' per-instance results (`sc_results/2026/scores.csv`, 13,200 rows = 400 instances x 33 solvers; winner 276 solved, PAR-2 3647.02, as on the slides) | 400 distinct instances |
| our 391 against those 400 | **20 shared**, 371 only ours, 380 only the scored list |
| the winner on the 20 shared | 15 credited officially, 17 solved in our October satsuma run |
| overlap with GBD's `main_2025` track | ours 118, scored list 8 |
| scored list against the site's `track_main_2026.uri` | first, last and sampled entries match (the uri list has 400 lines) |

The competition's news explains the tarball. 2026-03-17: the compilation
script is available, "For testing, benchmarks2026.csv includes last year's
submissions", and the script "will be used to compile this year's benchmark
set". 2026-08-10: "The instances used in this year's competition are now
tagged and ready for download in the GBD", with `track_main_2026.uri` in the
downloads section.

## How it happened

Commit 049aa2e, 2026-08-05, archived the selection "from the competition's
benchmark-compilation-script tarball" because both GBD hosts were down that
day, five days before the organizers published the scored list. Three signals
were there and were explained away instead of checked:

- all 400 instances were "already on disk" for a competition whose new
  submissions we had never downloaded;
- the winner's own pipeline solved 334 of 400 here against 276 officially,
  which the paper attributed to a 7.7-fold "environment factor" while noting
  that the single-thread benchmark ratio of 1.9 "dramatically underpredicts"
  it;
- from 2026-10-04 the per-instance results file was on disk, and the
  local-search study joined it to our index by hash without looking at the
  match rate (20 of 400).

## What stands and what does not

Stands: every measurement, as a measurement on the March test selection;
the comparison among the four arms on it (same list, same machine); the
certificates; the stage costs; everything about the 2022 anniversary track,
whose list comes from GBD's `anni_2022` tag and whose 2022 results file
matches it instance for instance.

Withdrawn:
- any statement that these results are on the SAT Competition 2026 main-track
  benchmarks, or that hydra_satsuma / hydra_circuit_satsuma beat the 2026
  winner on the competition's instances. The four instances only
  hydra_circuit_satsuma solves on the March list (gm16spwtrc, gm20spctrc,
  gm16spwtcl by the circuit stage, mchess_20 by the Cook prover) are not in
  the scored list; the scored list has no multiplier-verification and no
  mutilated-chessboard formulas.
- the "environment factor" of 7.7 (7.2 in October) in
  `doc/hydra_satsuma_solver.tex`, a comparison of solved counts on two
  different lists.
- "2026 main track: 4 unique wins in 391, 1.0%" and "118 of the 2025 main
  track are also in the 2026 main track" in `doc/data/main_2025_stage_scan.md`
  and the anniversary paper: both describe the March list.

## What we can already say about the scored list

89 of its 400 instances have been run here with both arms (75 in the
anniversary duo run, 14 in the October runs):

| on those 89 | solved |
|---|---|
| winner, official result | 59 |
| satsuma here | 63 |
| hydra_circuit_satsuma here | 63 |

No unique win among them; a stage decides two (clqcl_25_7_6 by Cook,
mod2-rand3bip-sat-250-3 by XOR), both of which satsuma also solves. The four
instances solved here and not credited officially took 2,775 to 4,331 s here.
On the 44 instances both solved with an official time of at least 30 s, the
official time over ours has median 1.84 (quartiles 1.54 to 2.03): the M4 Pro
is about 1.8 times faster per job than the competition's nodes, which is the
single-thread ratio of 1.9 the paper had dismissed.

Over the whole scored list the winner leaves 124 unsolved; 46 of those no
entrant solved and 78 some other entrant did.

## The scored list: index, stage scan, symmetry probe (2026-11-27, evening)

With Greg's approval the two list files and the 301 missing instances were
downloaded (1.90 GB, all pass `xz -t`). `track_main_2026.uri` has SHA-256
`d4e5d768...b995` and the site's current `selected_benchmarks.csv`
`db5b438f...1bb4`, as the review reported; both name exactly the 400
instances of `scores.csv` (asserted). They are archived as
`tools/gbd/sc2026_track_main_2026.uri` and
`tools/gbd/sc2026_scored_selected_benchmarks.csv`; the index is
`sat_benchmarks/main_track_2026_scored.jsonl` (146 SAT, 146 UNSAT, 108
unknown by the organizers' column).

Stage scan (`tools/gbd/stage_scan.py`, 462 s in all): the stages decide **19
of 400**; the circuit stage fires on none (351 decline, 30 over the clause
cap).

| stage | instances | the winner's official result on them |
|---|---|---|
| Cook | 10: 6 exam-scheduling, 2 clique-coloring, 2 sudoku-php | all solved in under 1 s |
| factoring | 1: Carry_Bits_Fast_12 | solved, 7.6 s |
| XOR | 8: 7 lights-out, mod2-rand3bip-sat-250-3 | 6 solved in 32 to 2,184 s, **2 timeouts** |

The two the winner failed officially are lightsout_sat_24_unbounded_direct_corner_0
(UNSAT; 2 of 33 entrants solved it, best 3,286 s) and
lightsout_sat_24_unbounded_totalizer_corner_0 (UNSAT; 7 of 33, best 838 s).
The XOR stage refutes them in 9 ms and 30 ms. No stage verdict disagrees with
the organizers' expected status.

Symmetry probe (`tools/gbd/sym_probe.py`): satsuma's symmetry step alone
derives the empty clause on all 10 Cook-decided instances and finds no
symmetry on the 7 lights-out instances, on Carry_Bits_Fast_12 and on the
random parity system. So the only possible unique wins on the scored list are
the two lights-out instances, and whether they are depends on kissat finishing
them within 5,000 s on a machine 1.8 times faster than the one it timed out
on. Expected gain otherwise: speed wins on the other five lights-out instances.

Paired run started 2026-11-27 22:41: `runs/main_2026_scored_duo`, satsuma and
hydra_circuit_satsuma, 10 cores, checks off, paired reuse, the official
results attached as the reference (33 entrants; winner 276 solved, PAR-2
3647.02, reproduced from `scores.csv`).

## To fix

1. Build the scored list's index from `track_main_2026.uri` and the updated
   `selected_benchmarks.csv`; 99 of its instances are on disk, 301 are not
   (1.90 GB compressed at benchmark-database.de, largest 198 MB).
2. Stage scan and symmetry probe on it, then the duo run (about 21 hours on
   10 cores for the satsuma arm with checks off).
3. Rename the March list's index and reports so nothing is called
   "official", and rewrite the paper's evaluation around the scored list.
4. Rule for the future: a benchmark list is called a competition's set only
   after its hashes match the organizers' per-instance results file.

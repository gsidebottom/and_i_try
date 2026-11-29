# satsuma vs hydra_circuit_satsuma on main_track_2026_scored.jsonl, 5000 s

400 of 400 instances done by both; checks off; sat at 1045f7e; duo run `/Users/greg/projects/sat_benchmarks/runs/main_2026_scored_duo`, started 2026-11-27 22:41.

## Changes during the run

- 2026-11-27 22:41: reuse on; hydra_circuit_satsuma runs its own stages only and takes satsuma's result on a hand-off (rows marked reused_from).
- 2026-11-27 22:41 (sat 1045f7e, after 0 of these instances were done by both; jobs started later use it): the list the 2026 main track was scored on (track_main_2026.uri, 400 instances, equal to the instances of the organizers' scores.csv); stage scan before the run: Cook 10, XOR 8 (7 lights-out), factoring 1, circuit stage fires on none; satsuma's symmetry step finds nothing on the lights-out instances, two of which the winner failed officially

## Score on the instances done by both

| backend | solved | SAT | UNSAT | timeout | other | PAR-2 | unique |
|---|---|---|---|---|---|---|---|
| satsuma | 289 | 136 | 153 | 111 | 0 | 3230.1 | 0 |
| hydra_circuit_satsuma | 291 | 136 | 155 | 109 | 0 | 3176.1 | 2 |

unique: solved by that backend and not by the other; PAR-2: the mean over these instances of the solve time, 10000 s for an unsolved one.

Time hydra_circuit_satsuma / satsuma on the 217 instances both solved in at least 5 s: geometric mean 1.015.

### Solved by hydra_circuit_satsuma only (2)

| instance | family | hydra_circuit_satsuma | satsuma |
|---|---|---|---|
| lightsout_sat_24_unbounded_direct_corner_0_unsat.sanitized | lights-out | UNSAT 0.0 s | TIMEOUT |
| lightsout_sat_24_unbounded_totalizer_corner_0_unsat.sanitized | lights-out | UNSAT 0.0 s | TIMEOUT |

### Where satsuma is fastest relative to the other (both solved, at least 5 s)

| instance | family | satsuma | hydra_circuit_satsuma | hydra_circuit_satsuma / satsuma |
|---|---|---|---|---|
| scc_7216_12_0.5_0.2_11.af.sanitized | argumentation | 7.4 s | 11.0 s | 1.48 |
| scc_7216_12_0.5_0.2_11.af_463.sanitized | stable-semantics | 8.0 s | 10.9 s | 1.36 |
| latin_square_10.15.sanitized | graph-coloring | 13.0 s | 16.3 s | 1.25 |
| SC23_Timetable_C_481_E_50_Cl_32_D_6_T_50 | school-timetabling | 12.6 s | 14.9 s | 1.18 |
| case19.normalised | unknown-cases | 36.8 s | 42.6 s | 1.16 |
| Medium-result_b9.af_268.sanitized | argumentation | 23.8 s | 27.5 s | 1.15 |
| gus-md5-08 | cryptography | 44.7 s | 49.2 s | 1.10 |
| SC21_Timetable_C_527_E_71_Cl_35_S_35 | scheduling | 68.9 s | 75.4 s | 1.10 |
| Medium-result_b10.af_252.sanitized | argumentation | 27.0 s | 29.4 s | 1.09 |
| scc_6087_19_0.3_0.1_20.af_130.sanitized | stable-semantics | 7.6 s | 8.3 s | 1.08 |

## By family

| family | n | satsuma solved | satsuma PAR-2 | hydra_circuit_satsuma solved | hydra_circuit_satsuma PAR-2 |
|---|---|---|---|---|---|
| graph-coloring | 25 | 22 | 1263 | 22 | 1263 |
| allowable-seqence | 16 | 12 | 3332 | 12 | 3336 |
| boxfolding | 16 | 15 | 2664 | 15 | 2664 |
| cyclic-anti-bandwidth | 16 | 9 | 4923 | 9 | 4926 |
| ntil | 16 | 7 | 5996 | 7 | 5996 |
| argumentation | 15 | 15 | 326 | 15 | 327 |
| school-timetabling | 13 | 10 | 2347 | 10 | 2348 |
| exam-scheduling | 12 | 12 | 1 | 12 | 1 |
| linear-equations | 12 | 0 | 10000 | 0 | 10000 |
| multiplier-circuit-miters | 12 | 12 | 2467 | 12 | 2467 |
| stable-semantics | 12 | 11 | 907 | 11 | 908 |
| syndrome-decoding | 12 | 8 | 3925 | 8 | 3925 |
| van-der-waerden | 12 | 7 | 4448 | 7 | 4448 |
| xor-shifting | 11 | 0 | 10000 | 0 | 10000 |
| ecc-equivalence-checking | 10 | 10 | 9 | 10 | 9 |
| cryptography | 7 | 6 | 2161 | 6 | 2162 |
| lights-out | 7 | 5 | 3113 | 7 | 0 |
| station-repacking | 7 | 3 | 5774 | 3 | 5775 |
| chnl | 6 | 6 | 0 | 6 | 0 |
| count | 6 | 6 | 1 | 6 | 1 |
| datapath-equivalence-checking | 6 | 6 | 2712 | 6 | 2712 |
| scheduling | 5 | 3 | 4208 | 3 | 4211 |
| bitvector | 4 | 1 | 7627 | 1 | 7627 |
| minimum-disagreement-parity | 4 | 1 | 8188 | 1 | 8188 |
| sorting-networks | 4 | 1 | 7525 | 1 | 7527 |
| algorithm-equivalence-checking | 3 | 3 | 476 | 3 | 476 |
| cardinality-constraints | 3 | 3 | 83 | 3 | 83 |
| circuit-minimization | 3 | 0 | 10000 | 0 | 10000 |
| coloring | 3 | 1 | 6667 | 1 | 6667 |
| cril-misc | 3 | 3 | 810 | 3 | 810 |
| fpga-routing | 3 | 3 | 0 | 3 | 0 |
| greentao | 3 | 1 | 6712 | 1 | 6712 |
| miter | 3 | 3 | 15 | 3 | 15 |
| polynomial-multiplication | 3 | 2 | 3499 | 2 | 3500 |
| quasigroup-completion | 3 | 3 | 430 | 3 | 430 |
| 2d-strip-packing | 2 | 2 | 524 | 2 | 526 |
| algebra | 2 | 1 | 5139 | 1 | 5139 |
| baseball-lineup | 2 | 2 | 345 | 2 | 359 |
| clique-coloring | 2 | 2 | 0 | 2 | 0 |
| clique-formulas | 2 | 2 | 1 | 2 | 1 |
| cryptography-ascon | 2 | 2 | 180 | 2 | 181 |
| cryptography-cbmc | 2 | 2 | 174 | 2 | 176 |
| cryptography-simon | 2 | 2 | 0 | 2 | 0 |
| hamiltonian | 2 | 2 | 159 | 2 | 159 |
| minimal-disagreement-parity | 2 | 1 | 7138 | 1 | 7138 |
| multiplier-equivalence-checking | 2 | 2 | 586 | 2 | 586 |
| p-center | 2 | 2 | 0 | 2 | 0 |
| planning | 2 | 1 | 5004 | 1 | 5004 |
| prime-factoring | 2 | 1 | 5007 | 1 | 5007 |
| prime-testing | 2 | 0 | 10000 | 0 | 10000 |
| quantum-kochen-specker | 2 | 2 | 55 | 2 | 55 |
| social-golfer | 2 | 0 | 10000 | 0 | 10000 |
| software-verification | 2 | 2 | 62 | 2 | 62 |
| subgraph-isomorphism | 2 | 1 | 6392 | 1 | 6392 |
| subsumptiontest | 2 | 2 | 15 | 2 | 16 |
| sudoku-php | 2 | 2 | 0 | 2 | 0 |
| termination-analysis | 2 | 1 | 5629 | 1 | 5629 |
| tseitin-formulas | 2 | 1 | 5045 | 1 | 5000 |
| unknown-cases | 2 | 2 | 236 | 2 | 239 |
| 01-integer-programming | 1 | 1 | 611 | 1 | 617 |
| agile | 1 | 1 | 69 | 1 | 70 |
| antibandwidth | 1 | 1 | 3621 | 1 | 3623 |
| automata-synchronization | 1 | 0 | 10000 | 0 | 10000 |
| belpyramid-puzzle | 1 | 1 | 249 | 1 | 253 |
| binary-tree-parity | 1 | 0 | 10000 | 0 | 10000 |
| bioinformatics | 1 | 1 | 6 | 1 | 6 |
| cellular-automata | 1 | 1 | 433 | 1 | 436 |
| circuit-equivalence-checking | 1 | 1 | 606 | 1 | 606 |
| circuit-multiplier | 1 | 0 | 10000 | 0 | 10000 |
| crafted-cec | 1 | 1 | 71 | 1 | 71 |
| diagnosis | 1 | 1 | 101 | 1 | 104 |
| edge-matching | 1 | 1 | 189 | 1 | 189 |
| ensemble-computation | 1 | 1 | 102 | 1 | 102 |
| equivalence-chain-principle | 1 | 0 | 10000 | 0 | 10000 |
| equivalence-checking | 1 | 1 | 475 | 1 | 477 |
| erdos-discrepancy | 1 | 0 | 10000 | 0 | 10000 |
| fermat | 1 | 0 | 10000 | 0 | 10000 |
| generic-csp | 1 | 1 | 16 | 1 | 16 |
| genurq | 1 | 0 | 10000 | 0 | 10000 |
| gray_codes | 1 | 1 | 466 | 1 | 466 |
| grs-fp-comm | 1 | 1 | 2876 | 1 | 2879 |
| hard-cep | 1 | 0 | 10000 | 0 | 10000 |
| hardware-verification | 1 | 1 | 2 | 1 | 2 |
| hgen | 1 | 1 | 5 | 1 | 5 |
| independent-set-reconfiguration | 1 | 0 | 10000 | 0 | 10000 |
| influence-maximization | 1 | 1 | 2608 | 1 | 2609 |
| knights-problem | 1 | 1 | 123 | 1 | 125 |
| lam-discrete-geometry | 1 | 1 | 80 | 1 | 82 |
| linvrinv | 1 | 1 | 857 | 1 | 857 |
| matrix-multiplication | 1 | 0 | 10000 | 0 | 10000 |
| maxsat-optimum | 1 | 1 | 316 | 1 | 317 |
| md5-equivalence-checking | 1 | 1 | 7 | 1 | 7 |
| mosoi-289 | 1 | 0 | 10000 | 0 | 10000 |
| multiplier-circuits | 1 | 1 | 4 | 1 | 0 |
| oddball-weighing | 1 | 1 | 3462 | 1 | 3462 |
| or_randxor | 1 | 1 | 10 | 1 | 10 |
| ordering-principle-xor | 1 | 1 | 78 | 1 | 78 |
| philips | 1 | 1 | 82 | 1 | 82 |
| ramsey | 1 | 1 | 86 | 1 | 86 |
| rbsat | 1 | 1 | 54 | 1 | 54 |
| register-allocation | 1 | 1 | 0 | 1 | 0 |
| relativized-pigeon-hole | 1 | 1 | 0 | 1 | 0 |
| satcoin | 1 | 1 | 313 | 1 | 313 |
| set-covering | 1 | 1 | 17 | 1 | 17 |
| sgen-balanced | 1 | 1 | 234 | 1 | 234 |
| sliding-puzzle | 1 | 1 | 2512 | 1 | 2513 |
| st-connectivity-principle | 1 | 0 | 10000 | 0 | 10000 |
| stedman-triples | 1 | 0 | 10000 | 0 | 10000 |
| sudoku | 1 | 1 | 2168 | 1 | 2171 |
| sum-of-3-cubes | 1 | 1 | 2 | 1 | 3 |
| tensors | 1 | 1 | 51 | 1 | 51 |
| tree-decomposition | 1 | 1 | 2595 | 1 | 2595 |
| trigonometric-functions | 1 | 1 | 334 | 1 | 338 |
| unknown | 1 | 1 | 2 | 1 | 2 |
| xor-chain | 1 | 0 | 10000 | 0 | 10000 |

## Against the reference field: SC2026 main track, 33 entrants (all tracks' sequential solvers)

The same 400 instances; its times are on the competition's machines, so the counts compare and the PAR-2 values only roughly. Over the whole set its virtual best solved 354 of 400; its winner by PAR-2, anders_satsuma-iter-kissat[main], 276; its most solved, anders_satsuma-iter-kissat[main], 276.

| solver | solved | SAT | UNSAT | PAR-2 |
|---|---|---|---|---|
| satsuma (here) | 289 | 136 | 153 | 3230.1 |
| hydra_circuit_satsuma (here) | 291 | 136 | 155 | 3176.1 |
| virtual best (reference) | 354 | 191 | 163 | 1495.5 |
| anders_satsuma-iter-kissat[main], winner (reference) | 276 | 127 | 149 | 3647.0 |

## Soundness

Mismatches with the recorded status: none.
Runs without a verdict and a nonzero exit: none.

## Cactus plot

![cactus plot](duo_main_track_2026_scored_5000_satsuma_vs_hydra_circuit_satsuma.png)


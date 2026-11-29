# satsuma vs hydra_star_satsuma on main_track_2026_scored.jsonl, 5000 s

400 of 400 instances done by both; checks off; sat at 3914904; duo run `/Users/greg/projects/sat_benchmarks/runs/main_2026_scored_star_full`, started 2026-11-29 16:33. Binary `/Users/greg/projects/sat_benchmarks/runs/bin/sat.ait-3914904` (sha256 02c87e8e6f219409). satsuma's rows are copied from the run `/Users/greg/projects/sat_benchmarks/runs/main_2026_scored_duo` (sat at 1045f7e).

## Changes during the run

- 2026-11-29 16:33: reuse on; hydra_star_satsuma runs its own stages only and takes satsuma's result on a hand-off (rows marked reused_from).

## Score on the instances done by both

| backend | solved | SAT | UNSAT | timeout | other | PAR-2 | unique |
|---|---|---|---|---|---|---|---|
| satsuma | 289 | 136 | 153 | 111 | 0 | 3230.1 | 0 |
| hydra_star_satsuma | 320 | 162 | 158 | 80 | 0 | 2319.4 | 31 |

unique: solved by that backend and not by the other; PAR-2: the mean over these instances of the solve time, 10000 s for an unsolved one.

Time hydra_star_satsuma / satsuma on the 210 instances both solved in at least 5 s: geometric mean 0.732.

### Solved by hydra_star_satsuma only (31)

| instance | family | hydra_star_satsuma | satsuma |
|---|---|---|---|
| two-trees-1023v.sanitized | binary-tree-parity | SAT 0.0 s | TIMEOUT |
| 6.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 10.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 12.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 16.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 9.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 4.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 1.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 13.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 15.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 14.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 8.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| 2.sanitized | linear-equations | SAT 0.0 s | TIMEOUT |
| lightsout_sat_24_unbounded_totalizer_corner_0_unsat.sanitized | lights-out | UNSAT 0.2 s | TIMEOUT |
| lightsout_sat_24_unbounded_direct_corner_0_unsat.sanitized | lights-out | UNSAT 0.4 s | TIMEOUT |
| toughsat_factoring_inf | prime-factoring | SAT 0.6 s | TIMEOUT |
| fastlec_cep_14_T27_58.sanitized | hard-cep | UNSAT 1.1 s | TIMEOUT |
| xorshift_r16_119.sanitized | xor-shifting | SAT 1.2 s | TIMEOUT |
| xorshift_r14_85.sanitized | xor-shifting | SAT 1.3 s | TIMEOUT |
| xorshift_r14_110.sanitized | xor-shifting | SAT 4.2 s | TIMEOUT |
| par32-4-c.shuffled | minimal-disagreement-parity | SAT 5.6 s | TIMEOUT |
| xorshift_r14_7.sanitized | xor-shifting | SAT 6.8 s | TIMEOUT |
| xorshift_r14_31.sanitized | xor-shifting | SAT 9.2 s | TIMEOUT |
| xorshift_r15_104.sanitized | xor-shifting | SAT 10.1 s | TIMEOUT |
| xorshift_r16_180.sanitized | xor-shifting | SAT 15.5 s | TIMEOUT |
| xorshift_r14_42.sanitized | xor-shifting | SAT 19.6 s | TIMEOUT |
| mdp-32-12-unsat | minimum-disagreement-parity | UNSAT 21.3 s | TIMEOUT |
| xorshift_r15_175.sanitized | xor-shifting | SAT 25.0 s | TIMEOUT |
| xorshift_r15_191.sanitized | xor-shifting | SAT 38.6 s | TIMEOUT |
| mdp-32-14-unsat | minimum-disagreement-parity | UNSAT 48.0 s | TIMEOUT |
| xorshift_r15_113.sanitized | xor-shifting | SAT 55.9 s | TIMEOUT |

### Where hydra_star_satsuma is fastest relative to the other (both solved, at least 5 s)

| instance | family | satsuma | hydra_star_satsuma | hydra_star_satsuma / satsuma |
|---|---|---|---|---|
| mdp-32-11-sat | minimum-disagreement-parity | 2750.7 s | 9.4 s | 0.00 |
| par32-4.shuffled | minimal-disagreement-parity | 4275.9 s | 46.7 s | 0.01 |
| bwobdm_28_56.sanitized | multiplier-circuit-miters | 2831.2 s | 53.5 s | 0.02 |
| sbdp4_138.sanitized | datapath-equivalence-checking | 3248.5 s | 65.3 s | 0.02 |
| bwoadm_28_5.sanitized | multiplier-circuit-miters | 2927.7 s | 59.9 s | 0.02 |
| bdmdm_28_1.sanitized | multiplier-circuit-miters | 2764.5 s | 61.6 s | 0.02 |
| bwodo_28_7.sanitized | multiplier-circuit-miters | 2284.9 s | 54.2 s | 0.02 |
| bdodo_28_6.sanitized | multiplier-circuit-miters | 2811.0 s | 67.3 s | 0.02 |
| bdobwm_28_54.sanitized | multiplier-circuit-miters | 2598.6 s | 63.1 s | 0.02 |
| bdmbwm_28_94.sanitized | multiplier-circuit-miters | 2148.0 s | 54.1 s | 0.03 |

### Where satsuma is fastest relative to the other (both solved, at least 5 s)

| instance | family | satsuma | hydra_star_satsuma | hydra_star_satsuma / satsuma |
|---|---|---|---|---|
| SC23_Timetable_C_481_E_50_Cl_32_D_6_T_50 | school-timetabling | 12.6 s | 20.8 s | 1.65 |
| scc_7216_12_0.5_0.2_11.af.sanitized | argumentation | 7.4 s | 10.4 s | 1.40 |
| scc_7216_12_0.5_0.2_11.af_463.sanitized | stable-semantics | 8.0 s | 10.5 s | 1.31 |
| latin_square_10.15.sanitized | graph-coloring | 13.0 s | 15.8 s | 1.22 |
| mrpp_8x8_20_14 | planning | 7.8 s | 9.4 s | 1.21 |
| case19.normalised | unknown-cases | 36.8 s | 42.2 s | 1.15 |
| Medium-result_b9.af_268.sanitized | argumentation | 23.8 s | 27.0 s | 1.14 |
| as-p41-l15-o10-567.sanitized | allowable-seqence | 23.7 s | 25.8 s | 1.09 |
| as-p31-l12-o9-56.sanitized | allowable-seqence | 10.7 s | 11.6 s | 1.09 |
| scc_6087_19_0.3_0.1_20.af_130.sanitized | stable-semantics | 7.6 s | 8.2 s | 1.08 |

## By family

| family | n | satsuma solved | satsuma PAR-2 | hydra_star_satsuma solved | hydra_star_satsuma PAR-2 |
|---|---|---|---|---|---|
| graph-coloring | 25 | 22 | 1263 | 22 | 1263 |
| allowable-seqence | 16 | 12 | 3332 | 12 | 3336 |
| boxfolding | 16 | 15 | 2664 | 15 | 2664 |
| cyclic-anti-bandwidth | 16 | 9 | 4923 | 9 | 4926 |
| ntil | 16 | 7 | 5996 | 7 | 5996 |
| argumentation | 15 | 15 | 326 | 15 | 327 |
| school-timetabling | 13 | 10 | 2347 | 10 | 2349 |
| exam-scheduling | 12 | 12 | 1 | 12 | 1 |
| linear-equations | 12 | 0 | 10000 | 12 | 0 |
| multiplier-circuit-miters | 12 | 12 | 2467 | 12 | 58 |
| stable-semantics | 12 | 11 | 907 | 11 | 908 |
| syndrome-decoding | 12 | 8 | 3925 | 8 | 3926 |
| van-der-waerden | 12 | 7 | 4448 | 7 | 4448 |
| xor-shifting | 11 | 0 | 10000 | 11 | 17 |
| ecc-equivalence-checking | 10 | 10 | 9 | 10 | 9 |
| cryptography | 7 | 6 | 2161 | 6 | 2156 |
| lights-out | 7 | 5 | 3113 | 7 | 0 |
| station-repacking | 7 | 3 | 5774 | 3 | 5776 |
| chnl | 6 | 6 | 0 | 6 | 0 |
| count | 6 | 6 | 1 | 6 | 1 |
| datapath-equivalence-checking | 6 | 6 | 2712 | 6 | 49 |
| scheduling | 5 | 3 | 4208 | 3 | 4211 |
| bitvector | 4 | 1 | 7627 | 1 | 7627 |
| minimum-disagreement-parity | 4 | 1 | 8188 | 3 | 2520 |
| sorting-networks | 4 | 1 | 7525 | 1 | 7527 |
| algorithm-equivalence-checking | 3 | 3 | 476 | 3 | 476 |
| cardinality-constraints | 3 | 3 | 83 | 3 | 83 |
| circuit-minimization | 3 | 0 | 10000 | 0 | 10000 |
| coloring | 3 | 1 | 6667 | 1 | 6667 |
| cril-misc | 3 | 3 | 810 | 3 | 810 |
| fpga-routing | 3 | 3 | 0 | 3 | 0 |
| greentao | 3 | 1 | 6712 | 1 | 6712 |
| miter | 3 | 3 | 15 | 3 | 16 |
| polynomial-multiplication | 3 | 2 | 3499 | 2 | 3500 |
| quasigroup-completion | 3 | 3 | 430 | 3 | 430 |
| 2d-strip-packing | 2 | 2 | 524 | 2 | 526 |
| algebra | 2 | 1 | 5139 | 1 | 5139 |
| baseball-lineup | 2 | 2 | 345 | 2 | 360 |
| clique-coloring | 2 | 2 | 0 | 2 | 0 |
| clique-formulas | 2 | 2 | 1 | 2 | 1 |
| cryptography-ascon | 2 | 2 | 180 | 2 | 181 |
| cryptography-cbmc | 2 | 2 | 174 | 2 | 176 |
| cryptography-simon | 2 | 2 | 0 | 2 | 46 |
| hamiltonian | 2 | 2 | 159 | 2 | 159 |
| minimal-disagreement-parity | 2 | 1 | 7138 | 2 | 26 |
| multiplier-equivalence-checking | 2 | 2 | 586 | 2 | 60 |
| p-center | 2 | 2 | 0 | 2 | 1 |
| planning | 2 | 1 | 5004 | 1 | 5005 |
| prime-factoring | 2 | 1 | 5007 | 2 | 7 |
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
| antibandwidth | 1 | 1 | 3621 | 1 | 3626 |
| automata-synchronization | 1 | 0 | 10000 | 0 | 10000 |
| belpyramid-puzzle | 1 | 1 | 249 | 1 | 253 |
| binary-tree-parity | 1 | 0 | 10000 | 1 | 0 |
| bioinformatics | 1 | 1 | 6 | 1 | 6 |
| cellular-automata | 1 | 1 | 433 | 1 | 436 |
| circuit-equivalence-checking | 1 | 1 | 606 | 1 | 606 |
| circuit-multiplier | 1 | 0 | 10000 | 0 | 10000 |
| crafted-cec | 1 | 1 | 71 | 1 | 4 |
| diagnosis | 1 | 1 | 101 | 1 | 104 |
| edge-matching | 1 | 1 | 189 | 1 | 189 |
| ensemble-computation | 1 | 1 | 102 | 1 | 104 |
| equivalence-chain-principle | 1 | 0 | 10000 | 0 | 10000 |
| equivalence-checking | 1 | 1 | 475 | 1 | 476 |
| erdos-discrepancy | 1 | 0 | 10000 | 0 | 10000 |
| fermat | 1 | 0 | 10000 | 0 | 10000 |
| generic-csp | 1 | 1 | 16 | 1 | 16 |
| genurq | 1 | 0 | 10000 | 0 | 10000 |
| gray_codes | 1 | 1 | 466 | 1 | 466 |
| grs-fp-comm | 1 | 1 | 2876 | 1 | 2879 |
| hard-cep | 1 | 0 | 10000 | 1 | 1 |
| hardware-verification | 1 | 1 | 2 | 1 | 3 |
| hgen | 1 | 1 | 5 | 1 | 5 |
| independent-set-reconfiguration | 1 | 0 | 10000 | 0 | 10000 |
| influence-maximization | 1 | 1 | 2608 | 1 | 2611 |
| knights-problem | 1 | 1 | 123 | 1 | 125 |
| lam-discrete-geometry | 1 | 1 | 80 | 1 | 82 |
| linvrinv | 1 | 1 | 857 | 1 | 857 |
| matrix-multiplication | 1 | 0 | 10000 | 0 | 10000 |
| maxsat-optimum | 1 | 1 | 316 | 1 | 320 |
| md5-equivalence-checking | 1 | 1 | 7 | 1 | 7 |
| mosoi-289 | 1 | 0 | 10000 | 0 | 10000 |
| multiplier-circuits | 1 | 1 | 4 | 1 | 0 |
| oddball-weighing | 1 | 1 | 3462 | 1 | 3462 |
| or_randxor | 1 | 1 | 10 | 1 | 11 |
| ordering-principle-xor | 1 | 1 | 78 | 1 | 78 |
| philips | 1 | 1 | 82 | 1 | 0 |
| ramsey | 1 | 1 | 86 | 1 | 86 |
| rbsat | 1 | 1 | 54 | 1 | 54 |
| register-allocation | 1 | 1 | 0 | 1 | 0 |
| relativized-pigeon-hole | 1 | 1 | 0 | 1 | 0 |
| satcoin | 1 | 1 | 313 | 1 | 316 |
| set-covering | 1 | 1 | 17 | 1 | 17 |
| sgen-balanced | 1 | 1 | 234 | 1 | 234 |
| sliding-puzzle | 1 | 1 | 2512 | 1 | 2513 |
| st-connectivity-principle | 1 | 0 | 10000 | 0 | 10000 |
| stedman-triples | 1 | 0 | 10000 | 0 | 10000 |
| sudoku | 1 | 1 | 2168 | 1 | 2171 |
| sum-of-3-cubes | 1 | 1 | 2 | 1 | 4 |
| tensors | 1 | 1 | 51 | 1 | 51 |
| tree-decomposition | 1 | 1 | 2595 | 1 | 2595 |
| trigonometric-functions | 1 | 1 | 334 | 1 | 338 |
| unknown | 1 | 1 | 2 | 1 | 2 |
| xor-chain | 1 | 0 | 10000 | 0 | 10000 |

## Soundness

Mismatches with the recorded status: none.
Runs without a verdict and a nonzero exit: none.

## Cactus plot

![cactus plot](duo_main_track_2026_scored_5000_satsuma_vs_hydra_star_satsuma.png)


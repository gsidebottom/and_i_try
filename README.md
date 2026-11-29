<p align="center">
  <img src="img/top3_songs_1965-07-20.webp" alt="Top 3 songs, July 20, 1965: 1. (I Can't Get No) Satisfaction, The Rolling Stones; 2. I'm Henry VIII, I Am, Herman's Hermits; 3. I Can't Help Myself (Sugar Pie Honey Bunch), Four Tops" width="57%">
  <a href="https://player.vimeo.com/video/188407373"><img src="https://i.vimeocdn.com/filter/overlay?src0=https%3A%2F%2Fi.vimeocdn.com%2Fvideo%2F598466471-ef727efe3ea93365b06b65f3f079359705db58fe3c8922671e73242e2032bdf3-d_640%3Fregion%3Dus&amp;src1=http%3A%2F%2Ff.vimeocdn.com%2Fp%2Fimages%2Fcrawler_play.png" alt="Devo playing Satisfaction on TV; click to play the video on Vimeo" width="40.8%"></a>
</p>

# [and_i_try](https://vimeo.com/188407373)

The hydra family of SAT solvers, built for the SAT Competition main track,
with the certificate formats, verified checkers and benchmark harness that go
with them.

- `hydra_satsuma`: structural stages in front of satsuma-iter+kissat, the
  2026 main-track winner. The stages are a Cook-shape prover, a factoring
  stage and an XOR/GF(2) stage. Each verdict carries a certificate.
- `hydra_circuit_satsuma`: the same with a circuit stage for multiplier
  miters, certified by DRAT prefixes.
- `hydra_star_satsuma`: the same with one switch per tactic and two more
  tactics, `linmod` (linear equations modulo a prime) and `sim` (exhaustive
  simulation of a circuit with few inputs). Their certificate formats, LINP
  and ESIM, have checkers written in Lean with soundness proofs.

The work began in the SAT track of the logic repo
([github.com/gsidebottom/logic](https://github.com/gsidebottom/logic)) and
was copied here on 2026-11-28 from its commit 83a3e3a. The originals stay
in logic until this repo is known to be in good shape. Commit hashes cited
in the documents up to that date are logic commits.

## Layout

| path | what |
|---|---|
| [`src/bin/sat.rs`](src/bin/sat.rs) | the solver, every backend: `sat -b hydra_satsuma`, `hydra_circuit_satsuma`, `hydra_star_satsuma`, `satsuma`, `hydra`, `cadical`, `boxes`, ... |
| [`src/bin/hydra_star_satsuma.rs`](src/bin/hydra_star_satsuma.rs) | the tactic-switch front end (`--cook --factoring --xor --circuit --linmod --sim`, `--no-<tactic>`, `--all`, `--none`) |
| `src/bin/` others | `sat-cover-verify`, `sat-drat-verify`, `cnf2aig`, `box_compile` |
| [`src/`](src) | the library: the stages (`cook_pbp`, `factoring`, `xor_gauss`, `parity_pbp`, `circuit`, `symbreak`), the tactics ([`hydra_star/`](src/hydra_star)), the vendored CaDiCaL's binding ([`cadical/`](src/cadical)), the matrix-method backends (`dual`, `boxes`, `controller`, `matrix`, `nnf_arena`), CNF and formula handling |
| [`vendor/cadical-3.0.1`](vendor/cadical-3.0.1) | CaDiCaL 3.0.1, built by [`build.rs`](build.rs); see [`cadical.md`](cadical.md) |
| [`proof/`](proof) | the Lean checkers `linp_check` and `esim_check` with their soundness theorems |
| [`tools/gbd/`](tools/gbd) | the benchmark harness: `duo.py` (paired runs), `run_benchmark.py`, `star_scan.py` and `stage_scan.py` (tactic scans with every answer checked), the organizers' 2026 lists, watchlists |
| [`tools/satsuma/`](tools/satsuma) | the container the satsuma-iter+kissat fall-through runs in |
| [`tools/`](tools) others | Cook proof generators, CNF structure tools, circuit and boxes tools, prototypes |
| [`doc/hydra_satsuma_solver.pdf`](doc/hydra_satsuma_solver.pdf) | the solver paper: pipeline, certificates, results on the scored 2026 list and on the March 2026 test selection |
| [`doc/hydra_star.md`](doc/hydra_star.md) | hydra_star_satsuma: tactics, LINP and ESIM, results, next steps |
| [`doc/ideas_watchlist.md`](doc/ideas_watchlist.md) | candidate stages and tactics, and which instances each would decide |
| [`doc/hydra_satsuma_2022_anniversary_results.pdf`](doc/hydra_satsuma_2022_anniversary_results.pdf) | the SC2022 anniversary-track study |
| [`doc/competition/`](doc/competition) | benchmark run reports (markdown, JSON, cactus plots) |
| [`doc/data/`](doc/data) | measurement notes and stage scans, including the erratum on the 2026 list |
| [`doc/CLPB.pdf`](doc/CLPB.pdf) | G. Sidebottom, Implementing CLP(B) using the connection theorem proving method and a clause management system, J. Symbolic Computation 15 (1993) 27–48 |
| `doc/` others | design notes: certificates (DRAT, VeriPB, GRAT), the boxes and dual backends, the Cook prover |
| [`benchmarks/`](benchmarks), [`lib/`](lib) | small benchmark formulas; the jq libraries `box_compile` and the boxes UI read |
| [`nested-boxes/`](nested-boxes), [`src/bin/web_app.rs`](src/bin/web_app.rs), [`app.sh`](app.sh) | the boxes UI: a React viewer that draws formulas as nested boxes, and the Rust server it calls for simplification, satisfiability, validity, paths, the jq library and compiled boxes; [`examples.json`](examples.json) holds its examples |
| [`Dockerfile`](Dockerfile), [`DOCKER.md`](DOCKER.md) | the boxes UI in one container |

Benchmark instances, run directories, the organizers' per-instance results
and pinned solver binaries live outside the repository, in
`/Users/greg/projects/sat_benchmarks`; the tools refer to it by that path.

## Build

```bash
cargo build --release
```

```bash
cd proof && lake build
```

```bash
tools/satsuma/build.sh
```

The first builds the solvers, CaDiCaL included. The second builds the Lean
checkers; `lake exe cache get` first fetches Mathlib's prebuilt files, which
only `Linp/Sound.lean` needs. The third builds the satsuma-iter+kissat
container image the satsuma-based backends call.

## The boxes UI

```bash
./app.sh start
```

Then open http://localhost:8080. The script builds `web_app` when its source
has changed, starts it on port 3001 and the Vite frontend on port 8080, and
writes their logs to `.logs/`; `./app.sh stop` stops both.
[`nested-boxes/README.md`](nested-boxes/README.md) has the details, and
[`DOCKER.md`](DOCKER.md) runs the whole UI in one container.

## Not here

The logic repo's matrix-multiplication work and its neural-SAT and
OpenEvolve experiments (`neural/`, `evo/`) stayed in logic.

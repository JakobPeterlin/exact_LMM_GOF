# Simulations for the exact conditional tests

Run these commands from this directory with Julia 1.12 and the included project and manifest. The fitted design, the symmetric whitener, the exact residual directions and the offset are implemented locally in `GOFLMM/`, `src/` and `scripts/`.

| Evidence in the paper | Simulation or analysis | Stored results |
| --- | --- | --- |
| Gaussian calibration, power and level-specific rejection | `scripts/exact1.jl`, `scripts/exact1_lib.jl`, `scripts/exact1_tables.jl`, `scripts/exact1_figures.jl` | `data/exp_pro/exact1/`, `tables/exact1/`, `plots/exact1/` |
| Offset comparison on the complete main grid | `scripts/exact1.jl`, `scripts/exact1_tables.jl` | `tables/exact1/exact-F-main.tex` |
| Omitted-slope stress comparison | `scripts/exact_F_stress.jl`, `scripts/exact_F_aggregate.py` | `data/exp_pro/exactF/rates.csv` |
| Two constructed cases (small residual dimension, many fixed effects) | `scripts/gaussian_failure.jl`, `scripts/calibration_figures.jl` | `data/exp_pro/gaussian_failure/`, `../figures/exact-calibration.csv` |
| Rotations and the two Gaussian scales along the residual dimension | `scripts/small_r.jl`, `scripts/small_r_lib.jl`, `scripts/small_r_tables.jl`, `scripts/calibration_figures.jl` | `data/exp_pro/small_r/`, `tables/small_r/`, `../figures/small-r-calibration.csv` |
| Refitting after rotation | `scripts/rewrite_rotation_check.jl`, `scripts/rewrite_rotation_table.py` | `data/exp_pro/rewrite_rotation/` |
| Two small studies (gasoline yield, rat growth; the paper's application) | `scripts/small_studies.jl` (run with `GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric`), `scripts/small_studies_figure.jl` | `data/external/box1950-rats.csv` (input), `data/exp_pro/small_studies/`, `tables/small_studies/`, `../figures/small-studies-processes.pdf` |
| Reading-time analysis (supplement) | `scripts/kb07_exactF.jl`, `scripts/kb07_exact_processes.jl` | `data/exp_pro/applicationRS/kb07*`, `../figures/kb07-exact-processes-paths.csv` |
| Joint test of the reading-time application | `scripts/kb07_joint.jl` (run with `GOFLMM_PROJECTION=P1`) | `data/exp_pro/applicationR/kb07-joint.csv`; reproduces the single-process entries of `kb07-tables.csv` |

```sh
julia +1.12 --project=. -e 'using Pkg; Pkg.instantiate()'
julia +1.12 --project=. scripts/exact1_tables.jl copy=0
julia +1.12 --project=. scripts/calibration_figures.jl out=/tmp/exact-calibration
julia +1.12 --project=. scripts/small_r_tables.jl copy=0
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/small_studies.jl run=0 copy=0
julia +1.12 --project=. scripts/small_studies_figure.jl
julia +1.12 --project=. scripts/kb07_exact_processes.jl --render-only
```

The five-design main table uses 1,000 replicates per cell and the `exact1` results. The study along the residual dimension uses 10,000 replicates per cell; `GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/small_r.jl workers=16` reruns it (about an hour and a half on 16 cores) and resumes an interrupted run, and without the raw chunks in `data/sims/small_r/` it prints the stored summaries. The earlier restricted main-design comparison in `exactF` used 500 replicates at the largest sample size. The stress table uses `exactF`. The historical ML/REML, projection, whitening and benchmark studies supply supplementary comparisons. Their run settings and storage conventions are in [the dated project record](README-shared-history.md). Graph calibration and the education comparison from the earlier combined project are archived in [provenance](../provenance/combined-project/). The current graph study belongs to Paper 3.

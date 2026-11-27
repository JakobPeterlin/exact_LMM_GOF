# GOFLMM simulations

> **Stored results (2026-10-12):** this repository stores the summaries of the simulations (CSV files in `data/exp_pro/` and `tables/`), from which every table and figure is rebuilt; the raw results (one JLD2 file per chunk of replicates, about 30 GB) are not kept. See [Stored results](#stored-results-and-the-sources-of-the-tables-and-figures).
>
> **2026-10-05 statistics correction:** the vendored selector and tied-indicator kernels have been corrected. The exports of the main study in `data/exp_pro/paper` (and `reml`) are those of the first run; the revalidated recomputation behind the paper's tables changed 16 ML rejection decisions, all at n = 250 (no rejection-rate cell by more than 0.0002), and its exports are in `data/exp_pro/paper_corrected` (and `reml_corrected`). **2026-10-11:** the vendored package was updated to the revalidated sources behind the paper (consistent evaluation of repeated design rows, see `GOFLMM/VENDORED.md`); `scripts/check_vendored.jl` verifies that it reproduces the stored kb07 p-values and the stored replicates bit for bit. See [STATISTICS_CORRECTION.md](STATISTICS_CORRECTION.md) for the scope of the 2026-10-05 change.

Simulation study and data examples for *Residual-process goodness-of-fit tests for linear mixed
models with several levels of random effects* (J. Peterlin). A
[DrWatson](https://juliadynamics.github.io/DrWatson.jl/stable/) project; the package `GOFLMM`
is vendored in `GOFLMM/` (the row-blocked implementation of the test with several smoothing
scales per test, see `GOFLMM/VENDORED.md`), so the folder is self-contained.

## Graph-calibrated F_G (20 October 2026)

`f_g/` contains the new paired comparison of F_G and the working-Gaussian F
reference: all 28 paper scenarios at n=250 and n=1000, plus four targeted
omitted-slope designs. The fixed-mean null is assessed before power. Only
aggregate results are retained. See `f_g/README.txt` for the protocol, commands,
finite-grid comparison, few-group limitations, tables and figures.
`f_g/FGGraphOLS.jl` is the identity-working-covariance version (Corollary
S-fg-fixed) and `f_g/FGGraphFast.jl` the sparse implementation of the same
calibration (no dense n-by-n object; identical output), used by
`scripts/egsingle_application.jl`.

## R marks (restructured paper, 16 October 2026)

The restructured paper defines the `O`-type marks with `R = I − [X, Z][X, Z]⁺` (the package's
`LMM_P1`) instead of `P = I − Z Z⁺`. Every script reads the environment variable `GOFLMM_PROJECTION`
(`P`, the default, or `P1`): with `P1` the models are built with `LMM_P1` and all results go to
folders with the suffix `R` (`data/sims/paperR`, `data/exp_pro/paperR`, `tables/paperR`, `plots/paperR`,
`data/exp_pro/applicationR`, `tables/round2R`, …), so that the P-mark results stay where they are.
The runs of the restructured paper: `GOFLMM_PROJECTION=P1` with `run_simulations.jl paper` (small
sizes `workers=16 threads=1`, then `ns=16000,32000 workers=8 threads=2`), `reml`, `analyse.jl paper|reml`,
`benchmark.jl`, `factorial.jl`, `extraA.jl stress only=weak`, `extraA.jl analyse`, `extraA.jl localise`,
`localisation_table.jl`, `power_table.jl`, `application.jl kb07 radon`, `kb07_tables.jl`
(the kb07 tables: Gaussian construction for `F`, exact test for the `O`-type processes, ML and REML),
`paper_figures.jl`, `gaussian_failure.jl` (the constructed cases in which the Gaussian construction
fails), `radon_table.jl` (the radon table with the exact test), `pcompare_tables.jl` and `weak_slopes_table.jl` (tables from the projection comparison
`projection_compare.jl` and from the stress study); `data/sims/paperR/queue.sh` and `queue2.sh` are
the queues of 16 October 2026. The tables are copied to `../paper/tables/` and the figures to
`../paper/figures/`.

## Symmetric-root whitener of F (17 October 2026)

The paper's fixed-part process `F` whitens with the symmetric root `V̂^{-1/2}`; the package's
default `whitening=:cholesky` is the structured Cholesky-type factor of the one-level
implementation (`F_C` in the supplement), which is faster when a crossed factor joins many
groups into one connected component but depends on the labelling of the groups. Every script
reads the environment variable `GOFLMM_WHITENING` (`cholesky`, the default, or `symmetric`);
with `symmetric` the models are built with `whitening=:symmetric` and the result folders carry
the further suffix `S` (`data/sims/paperRS`, `tables/paperRS`, `data/exp_pro/applicationRS`, …).
The study of the paper is `GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric` for every design
and size except the three-level design at `n = 16 000` and `32 000`, whose chunks are copied from
`paperR` (the `O`-type results are identical by construction; `F` there is `F_C`, footnoted in
Table 1): `data/sims/paperRS/queue.sh` and `queue2.sh` are the queues of 17 October 2026.
`whitener_compare.jl` compares the two whiteners on the paper's replicates (Table
S-whitener-compare), `whitener_timing.jl` and `whitener_timing_table.jl` time them against the
`MixedModels.jl` fit (Table S-whitener-timing), and `error_scales_table.jl` writes the
observation-error table of the supplement from the stored robust summary.

## Technical report

`report/report.tex` is the technical report cited by the paper (Peterlin,
2026, "Residual-process goodness-of-fit tests for linear mixed models with
several levels of random effects: technical report"): the complete long-form
theory with its extensions, the worked nested and crossed examples, the radon
example, the benchmark against likelihood-ratio and RESET tests and all
tables of the study. `report/report.pdf` is the built copy; rebuild with
`cd report && latexmk -pdf report.tex` (its `tables/` and `figures/` are
copies of the files produced by the scripts of this repository). The paper
and its Supplementary Information cite the report by section and statement
numbers, so a change here requires rebuilding them as well.

## Requirements

* Julia **1.12** (`juliaup add 1.12`; the Manifest was resolved with 1.12.7). Julia 1.13.0 has a
  multithreaded GC bug ([JuliaLang/julia#63217](https://github.com/JuliaLang/julia/issues/63217)).
* macOS on Apple silicon: BLAS/LAPACK go to Accelerate through `AppleAccelerate.jl`
  (`GOFLMM_ACCELERATE=0` keeps OpenBLAS; other platforms use OpenBLAS).

```sh
julia +1.12 --project=. -e 'using Pkg; Pkg.instantiate()'
```

## Running

```sh
julia +1.12 --project=. scripts/run_simulations.jl            # smoke test (default), ~1 min
julia +1.12 --project=. scripts/analyse.jl                    # its tables and figures
julia +1.12 --project=. scripts/timing.jl paper 2             # cost of the paper run (and on a 2× faster machine)
julia +1.12 --project=. scripts/run_simulations.jl paper      # the paper's simulations
julia +1.12 --project=. scripts/analyse.jl paper
julia +1.12 --project=. scripts/run_simulations.jl reml       # the REML companion study
julia +1.12 --project=. scripts/analyse.jl reml
julia +1.12 --project=. -t auto scripts/application.jl        # the data examples
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/intro_example.jl rep=2 process=F   # Fig. 1 of the paper: F under the correct model and with x1^2 omitted (about a minute)
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/processes_example.jl   # Fig. 2 of the paper: the four processes of two data sets (about a minute)
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/exact_F_power.jl design=nested hypothesis=fixed n=1000 reps=1000 out=...   # exact F test, main-study replicates
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/exact_F_stress.jl design=nested_between hypothesis=H0 reps=1000 out=...   # exact F test, f_g stress designs
python3 scripts/exact_F_aggregate.py <dir of the per-replicate csv files>   # -> data/exp_pro/exactF/ (Tables S-exact-F of the supplement)
cd f_g && julia +1.12 -t 8 --project=.. ols_working.jl   # F_G: fitted against identity working covariance (Corollary S-fg-fixed), paired
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 -t 8 --project=. scripts/egsingle_application.jl   # Section 7.2 and S10.1 (egsingle); EGSINGLE_PROTOTYPE=1 adds the dense F_G check
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 -t 8 --project=. f_g/validate_fast.jl > f_g/results/implementation/validation.txt   # FGGraphFast.jl against the prototype (Table S-fg-implementation)
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 -t 8 --project=. scripts/leverage_errors.jl   # leverage of the designs (Table S-ng-leverage) and the group-size experiment under non-Gaussian errors (Table S-ng-groupsize); LEVERAGE_ONLY=1 for the first part
julia +1.12 --project=. --threads=8 f_g/run.jl phase=size R=500 B=399 ns=4000,16000 designs=nested,crossed hypotheses=H0,slope1 impl=fast out=f_g/results/large_size     # F_G at n = 4000 and 16000 (Table S-fg-large)
julia +1.12 --project=. --threads=8 f_g/run.jl phase=power R=300 B=399 ns=4000,16000 designs=nested,crossed hypotheses=fixed,fixed_slope1 impl=fast out=f_g/results/large_power
#   (run as four jobs: large_{size,power}_nested with ns=4000,16000, large_{size,power}_crossed with ns=4000, and large_{size,power}_crossed16 with ns=16000, R=300/200: 2.5 h and 1.5 h per null cell, 1.6 h and 1 h per alternative cell)
```

`run_simulations.jl <config> key=value …` overrides integer fields, e.g. `workers=6`, and `ns`
(a comma-separated list), so a part of the grid can run with its own layout. A run
writes one file per chunk of replicates to `data/sims/<config>/<design>/<hypothesis>/`; finished
chunks are skipped, so an interrupted run resumes when started again. Progress is logged to
`data/sims/<config>/log.txt`.

`analyse.jl <config>` summarises the raw results of a run into CSV files in `data/exp_pro/<config>/`
and builds the tables and figures from those files. When there are no raw results (the state of this
repository: `data/sims/` is not kept), it builds the same tables and figures from the stored
CSV files, so `scripts/analyse.jl paper` works as it stands and simulates nothing.

The `paper` and `reml` configurations are set up for the machine of the study (64 GB Apple M2
Ultra, 16 performance cores): 8 workers with 2 threads each and a memory budget of 48 GiB. The
results do not depend on the numbers of workers and threads. The run of 2026-10-04/05 took
14.6 h: `paper ns=32000,16000 workers=8 threads=2` (11.9 h; at n = 32,000 eight two-threaded
workers have 29% more throughput than sixteen single-threaded ones) and then the smaller sizes
with `workers=16 threads=1` (2.7 h); the REML study took 0.6 h (`report.md`).

## Layout

| path | content |
|---|---|
| `GOFLMM/` | the package; `src/simulate_paper.jl` holds the data-generating designs of the study, `src/pipeline.jl` the row-blocked test |
| `src/scenarios.jl` | designs (random-effect structures) and hypotheses (fitted models) |
| `src/configs.jl` | configurations `smoke`, `pilot`, `timing`, `paper`, `reml` (and `paper_v1`, the first run) and the labels of the smoothing scales |
| `src/runner.jl` | jobs, seeding, distributed execution, result files |
| `src/analysis.jl`, `src/tables.jl`, `src/plots.jl` | rejection rates, selected scales, LaTeX tables, figures |
| `src/application.jl` | data sets and model sequences of the data examples |
| `scripts/` | entry points (above) |
| `src/summaries.jl` | the stored summaries: reading them, the null p-value distribution functions, the provenance of a run |
| `data/exp_pro` | the stored results: rejection rates, selected scales, timings, null p-value distribution functions and provenance of every run (CSV) |
| `data/sims` | raw results per chunk, written by a run and removed once it is summarised (not kept, git-ignored) |
| `plots/<config>`, `tables/<config>` | figures (PDF; PNG copies with `GOFLMM_PNG=1` or `--png`) and tables (`booktabs`, `multirow`) |
| `*_v1` directories | the first run (2026-09-27: λ = ∞ and the absolute λ = 5, 2000 replicates), superseded |

## Stored results and the sources of the tables and figures

The raw results of a run (every p-value of every replicate, one JLD2 file per chunk in `data/sims/`)
are not kept: they take about 30 GB for the studies below and nothing in the paper is computed from
them directly. What is stored is the summary of every run, as CSV files, and every table and figure
is built from those files. A script that simulates and then summarises (`benchmark.jl`,
`exact_test.jl`, `factorial.jl`) rebuilds its tables from the stored summaries when no raw results
are present and simulates again only with `run=1`; `analyse.jl <config>` and
`extraA.jl analyse` summarise raw results when there are any and otherwise use the stored files.

| stored summary | content | tables and figures built from it |
|---|---|---|
| `data/exp_pro/paper/rejection_rates.csv` (first run), `data/exp_pro/paper_corrected/rejection_rates.csv` (revalidated) | rejection rate, Monte Carlo standard error, replicates, share of singular fits and failures per design, hypothesis, n, scale, process and statistic of the main study (14,080 cells) | the simulation figures (`scripts/paper_figures.jl`); the power table at n = 1000 and 4000 (`scripts/power_table.jl`); the size and power tables of `tables/paper/` (`scripts/analyse.jl paper`); the paper's summary of the null rejection rates and the report's tables of mean power and singular fits (from the revalidated export) |
| `data/exp_pro/paper{,_corrected}/selected_scales.csv` | shares of the selected multipliers of the data-driven rules | the scale-selection tables and figures |
| `data/exp_pro/paper/null_pvalue_ecdf.csv` | distribution functions of the null p-values at the largest n, on a grid of 0.005 | the p-value figures of `scripts/analyse.jl` |
| `data/exp_pro/paper{,_corrected}/timings.csv`, `failures.csv`, `provenance.csv` | mean fitting and test times, failed replicates, software and machine of the run | the timings quoted in the report |
| `data/exp_pro/reml/`, `data/exp_pro/reml_corrected/` | the same files for the REML companion study | the REML comparison of the report |
| `data/exp_pro/exact/exact_rates.csv`, `exact_rates_wide.csv`, `exact_replicates.csv` | Gaussian and exact-conditional rejection rates, their agreement, and d, r, ranks and the singular-fit flag of every replicate | the exact-test tables (`scripts/exact_test.jl`; the paper's versions with n = 4000 and the KS table are written by `scripts/exact_tables.py` of the paper folder from `exact_rates.csv`); the exact-test columns of the paper's summary of the null rejection rates |
| `tables/benchmark/benchmark_rates_{gof,named}.csv` | rejection rates of the paper's tests and of the Wald and likelihood-ratio tests on the same data sets | the benchmark table (`scripts/benchmark.jl`) |
| `data/exp_pro/factorial/factorial_rates.csv` | rejection rates, singular fits and numbers of distinct ordering values in the factorial scenario | the factorial table (`scripts/factorial.jl`) |
| `data/exp_pro/extraA/localisation.csv` | joint decisions of F, O and the level-specific processes in the main study | the localisation table (`scripts/localisation_table.jl`) |
| `data/exp_pro/extraA/robust_rates.csv`, `stress_rates.csv` | rejection rates under non-Gaussian errors and random effects; unbalanced crossing, weak slopes, near-zero components, correlated covariates | the tables of the sensitivity to the error distribution by scale, of weak slopes, of distributional sensitivity and of unbalanced crossed designs (each of their 257 entries equals the rate of its cell in these files) |
| `data/exp_pro/extraA/{mult,proj,boot,lrt,robust_pts,robust_pts3,mult_pts,mult_pts3,singular_size}*.csv` | multiplier and bootstrap constructions, the alternative projection, the likelihood-ratio and RESET comparators, point-share windows, sizes among singular fits | the comparisons quoted in the text of the paper and the report |
| `data/exp_pro/application/*.csv`, `tables/application/*.csv`, `tables/round2/kb07-residuals.csv` | p-values of every model, scale and process of the data examples; the kb07 diagnostics, exact and REML checks; the projected residuals | the application tables (`scripts/application.jl`, `scripts/kb07_diagnostics.jl`) and the kb07 figures (`scripts/paper_figures.jl`, which refits the random-intercept model) |
| `tables/benchmark/timing.csv` | single-thread running times | the timing table (`scripts/timing_single.jl`) |
| `data/exp_pro/{pilot,pilot_c1,pilot_v0,pilot_v1,paper_v1,smoke,smoke_v1,size_check}/` | rejection rates of the pilot runs, of the first version of the study and of the targeted size check | `report.md` (history of the study; not used in the paper) |

Two summaries need the p-values of the replicates and therefore cannot be recomputed from the stored
files: the joint decisions of `localisation.csv` and the sizes among singular fits of
`singular_size.csv`. Recomputing them, or anything else at the level of replicates, means running the
`paper` configuration again (14.6 h on the machine of the study); the seeds make every replicate
reproducible, and `scripts/check_vendored.jl` checks the package against stored replicates.

## Design of the study

Fixed design `[1, x₁, x₂, x₁²]` with `x₁, x₂ ~ U(0, 1)`, `β = (1, 1, 1, β_q)`, `σ = 1`.

| design | levels (random coefficients) | groups for `n` observations |
|---|---|---|
| `single` | subject `[1, x₁]` | `n/10` |
| `nested` | subject `[1, x₁]` ⊂ cluster `[1, x₂]` | `n/5`, `n/50` |
| `crossed` | subject `[1, x₁]` × item `[1, x₂]` | `√n × √n`, every pair once |
| `finite` | subject `[1, x₁]` ⊂ centre `[1]` | `n/10`, 5 (fixed) |
| `three` | subject `[1, x₁]` ⊂ cluster `[1, x₂]`, × item `[1]` | `n/10`, `n/50`, `√n` |

| hypothesis | data | fitted model |
|---|---|---|
| `H0` | `β_q = 0` | correct |
| `fixed` | `β_q = 1` | without `x₁²` |
| `slope1`, `slope2` | as `H0` | without the random slope of level 1 (2) |
| `slopes` | as `H0` | without both random slopes |
| `fixed_slope1` | `β_q = 1` | without `x₁²` and the slope of level 1 |
| `omit2`, `omit3` | as `H0` | without level 2 (3) |

Random-effect standard deviations are 1 for the intercepts (0.7 for the item intercept of
`three`) and 0.75 for the slopes; these are also the effect sizes of the slope alternatives.

**Tests.** Every replicate applies `F`, `O` and `O_l` (`l` = level of the design, not
MixedModels' term order) with the KS and CvM statistics and `B = n_p − 1 = 999` Gaussian
secondary processes; rejection when the Monte Carlo p-value `(1 + #{T# ≥ T})/(B + 1) ≤ α`,
`α = 0.05`. The smoothing scales (`weights` column of the results):

* `indicator`: λ = ∞;
* `c=1`, `c=2`, `c=10`, `c=100`, `c=1000`: λ = c / I, where I is the central 90% range (5% to 95%
  quantiles) of the ordering values of the process (its fitted values), i.e. a smoothing window
  of width I / c; the scales are evaluated on the same secondary processes;
* `adaptive`: the data-driven scale of the TEST paper, the maximum over c ∈ {1, 2, 10, 100, 1000}
  of the statistic standardized by its standard deviation over all n_p processes (the observed
  one included), calibrated by the same maximum of the secondary processes;
* `minp`: the data-driven scale by the smallest p-value (Tippett): every process gets, at every
  c, its Monte Carlo p-value among the n_p processes, and the minimum over c is calibrated in
  the same way; `c_sel` is the c selected by either rule.

**Configurations.**

| config | n | replicates | B | scales | fitting |
|---|---|---|---|---|---|
| `smoke` (default) | 200, 400 | 4 | 99 | all | ML |
| `pilot` | 250, 1k, 4k, 16k | 100 | 499 | all | ML |
| `paper` | 250 · 2^k, k = 0 … 7 (up to 32,000) | 5000 | 999 | all | ML |
| `reml` | 250, 1k, 4k, 16k; H0, `fixed`, `slope1`, `slope2` | 1000 | 999 | all | REML |

A side experiment, `data/exp_pro/pilot_c1`, ran the pilot with the scale set of the first
version of this study ({2, 10, 100, 1000}) extended by c = 1; it led to the final scale set
(see `report.md`).

## Reproducibility

* The seed of a replicate is a function of (base seed, design, `n`, replicate) only: all
  hypotheses of a design are evaluated on the same data sets, and a replicate is the same
  whatever the chunking or the number of workers.
* The package draws the secondary processes from fixed column chunks with their own streams,
  so the results do not depend on the number of threads either; all smoothing scales of a
  replicate use the same draws. The indicator-weight p-values of the smoke test are identical to
  those of the first implementation of the test.
* Every result file stores the configuration, the Julia and BLAS configuration, the host, the
  date, the peak memory and the vendored GOFLMM state; `provenance.csv` next to the summaries of a
  run records them (one row per distinct combination, with the number of result files and the
  dates of the first and the last one).
* The exports in `data/exp_pro/paper` and `data/exp_pro/reml` are those of the first run, which at
  n = 250 predates the window-selector correction of 2026-10-05 in 0.06% of its p-values (column
  c = 1000 and the minimum-p rule; see STATISTICS_CORRECTION.md). The paper's tables come from the
  revalidated recomputation, whose exports are `data/exp_pro/paper_corrected` and
  `data/exp_pro/reml_corrected` (with the revalidation certificate `revalidation_summary.toml`):
  16 of 14,080 ML rate cells and 4 of 4,672 REML cells differ, all at n = 250, by at most 0.0002 and
  0.001. The current package reproduces the revalidated values from the seeds.
* `data/exp_pro/paper/reference_replicates.csv` holds replicates 1 to 3 of seven scenarios at
  n = 1000 from the chunks of the paper run; `scripts/check_vendored.jl` checks that the package
  reproduces them bit for bit.

## Additional studies (2026-10-11)

Added for the Statistical Papers version of the paper (`../paper1/`); nothing under
`data/exp_pro`, `tables/paper`, `tables/application` or `plots/paper` from the runs
above was modified, the new outputs sit next to them. Every `.tex` table is also copied to
`../paper1/tables/` (the copies there may since have been edited for the manuscript, e.g. captions
and column selections; the versions in this project are the ones the scripts reproduce).

| study | script | outputs |
|---|---|---|
| kb07 diagnostics, REML check, exact-conditional calibration | `scripts/kb07_diagnostics.jl` | `tables/application/kb07-diagnostics.{tex,csv}`, `kb07-diagnostics-by-scale.csv`, `kb07-exact.{tex,csv}`, `kb07-reml.{tex,csv}` |
| benchmark against named-alternative tests (configuration `benchmark`) | `scripts/benchmark.jl` (jobs in `src/named_tests.jl`) | `tables/benchmark/benchmark.tex`, `benchmark_rates_{gof,named}.csv`, `paper_crosscheck.csv` |
| power table at n = 1000 and 4000 from the paper run | `scripts/power_table.jl` | `tables/paper/power-n1000-4000.tex` |
| single-thread running times | `scripts/timing_single.jl` | `tables/benchmark/timing.{tex,csv}` |
| every figure of the paper and its supplement, drawn with AlgebraOfGraphics (`src/plots.jl`) | `scripts/paper_figures.jl` (about 1 min; refits the kb07 random-intercept model) | `plots/paper/simulation-{main-CvM,full-CvM,full-KS,adaptive-CvM}.pdf`, `plots/application/kb07_intercepts_{processes,qq}.pdf`, copied to `../paper1/figures/` |

```sh
julia +1.12 --project=. -t 4 scripts/kb07_diagnostics.jl [copy=0]     # ~5 min; copy=0 leaves ../paper1/tables alone
julia +1.12 --project=. scripts/benchmark.jl [run=1] [copy=0]          # the table from the stored rates; run=1 simulates again (16 workers × 1 thread, ~7 min + ~2 min analysis)
julia +1.12 --project=. scripts/power_table.jl
VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 julia +1.12 --project=. -t 1 scripts/timing_single.jl
julia +1.12 --project=. scripts/paper_figures.jl [copy=0]              # the six figures of the paper; copy=0 leaves ../paper1/figures alone
julia +1.12 --project=. -t 4 scripts/check_vendored.jl                 # regression check of the vendored package (~5 min)
```

**kb07 diagnostics** (`scripts/kb07_diagnostics.jl`). For the five ML fits of the application:
rank(Z), rank[X, Z], r = n − rank[X, Z], d = ‖R y‖/(σ̂ √r) with R the projection onto col[X, Z]^⊥; the
grid variances of condition (PN), n⁻¹ s(t)ᵀ R s(t) over the fitted grid (maximum for KS, average for
CvM), for F, O, O_subj, O_item; the offset c_O = σ̂⁻¹ P M y and the extra covariance Δ_O = Σ_O − R of the
exact conditional representation (paper, Proposition 3) summarized by a_n, κ_n and tr Δ_O; the
distance of the effects-coded fixed design from the orthogonal split, max |Z_lᵀ x_k|. The script
recomputes all statistics densely (n = 1789) from the package's own Gaussian draws (`g.ws.Ξ0`, `Ξ1`)
with the orderings evaluated row by row in one fixed coefficient order, so that identical design rows
tie exactly (before 2026-10-11 the vendored package evaluated them with BLAS, which split the eight F
cell means into 10–13 floating-point values; since the update to the revalidated sources it evaluates
repeated rows consistently, and the dense values reproduce the package's export exactly). The
"exact conditional" calibration replaces the b-th secondary mark vector by c_a + d √r R ξ_b/‖R ξ_b‖
with the same ξ_b, orderings and scales (Proposition 3; primary and secondary statistics are then
conditionally i.i.d.). The REML fits of the five models are tested with the same draws.

**Benchmark** (configuration `benchmark`, `scripts/benchmark.jl`): the nested and crossed designs under
H0, `fixed`, `slope1`, `slope2` at n = 1000 and 4000, 1000 replicates (the first 1000 replicates of the
paper's seeds: the recomputed p-values are identical to the stored ones, `tables/benchmark/paper_crosscheck.csv`),
B = 999, ML, all scales and rules; and on the same data sets (`src/named_tests.jl`, a second pass that
redraws the replicate from its seed) the Wald z-test of x₁² in the fitted model augmented by x₁² and the
likelihood-ratio test of one additional correlated random slope per level, with the boundary-corrected
reference 0.5 χ²_k + 0.5 χ²_{k+1}, k the number of random coefficients of the level before the addition:
the omitted slope (k = 1, i.e. 0.5 χ²₁ + 0.5 χ²₂) where the fitted model lacks it, otherwise a slope of
the other covariate with true variance 0 (k = 2), which gives a size under H0. `run_config(config;
kind=:named)` runs the second pass; its files are `named_chunk=…_n=….jld2` next to the test results.

**Timing** (`scripts/timing_single.jl`, one Julia and one BLAS thread): one complete test (four
processes, both statistics, indicator weights, five relative scales, min-p, B = 999) for the kb07
random-intercept model and for the nested and crossed designs at n = 4000 and 32,000, with the fit,
the model structures (blocked Cholesky factorizations), the structured Cholesky step of the F
whitening and the whitening of the draws reported separately.

## Sensitivity and stress studies (2026-10-08/09)

Added for the referee rounds (scripts `scripts/extraA.jl`, the study library `scripts/extraA_lib.jl`
and `scripts/extraA_singular.jl`); a study writes its raw results to `data/sims/extraA/<study>/*.jld2` (one
file per chunk, finished chunks are skipped, log in `data/sims/extraA/log.txt`; not kept), and the stored
summaries are `data/exp_pro/extraA/*.csv` (written by `scripts/extraA.jl analyse`, which rewrites the
summary of a study only when its raw results are present). Nothing in them modifies the vendored package or the
results of the main study. The replicate seed of the modified-data studies is
`extra_seed(job, r)` (base seed 20261008); the comparator and bootstrap studies redraw the paper's own
replicates from `replicate_seed(20260925, design, n, r)` and work on the same data sets.

```sh
julia +1.12 --project=. scripts/extraA.jl <study> [workers=8] [threads=2] [reps=2000] [chunk=100] [smoke=1]
julia +1.12 --project=. scripts/extraA.jl analyse          # every study with raw results to data/exp_pro/extraA/*.csv
julia +1.12 --project=. scripts/extraA_singular.jl         # sizes among singular / nonsingular fits (needs the chunks of the main study)
```

| CSV (`data/exp_pro/extraA/`) | study (script argument) | content |
|---|---|---|
| `robust_rates.csv` | `robust` (0.95 h, 12 workers) | rejection rates of all tests with non-Gaussian errors (`dist` = `t3`, `exp`, `mix`) and/or random effects (`re_t3`, `re_exp`, `both_t3`, `both_exp`) against `gauss`; nested and crossed, H0, `fixed`, `slope1`, n = 250, 1000, 4000 (2000 replicates) and H0 at n = 16000 (1000) |
| `robust_pts_rates.csv`, `robust_pts3_rates.csv` | `robust_pts`, `robust_pts3` (1.0 h, 1.1 h) | the same cells with smoothing windows of at most a share f ∈ {0.1, 0.05, 0.02, 0.01} of the points (`_pts3`: also 1/3) instead of the relative scales |
| `mult_rates.csv` | `mult` (0.18 h) | Gaussian secondary processes against the Rademacher (wild-bootstrap) multiplier of the 2023 paper under `gauss`, `t3`, `exp` errors; nested and crossed, H0, n = 1000, 4000 (1000 replicates) and nested at n = 16000 (400) |
| `mult_pts_rates.csv`, `mult_pts3_rates.csv` | `mult_pts`, `mult_pts3` (0.16 h, 0.18 h) | the multiplier comparison with point-share windows |
| `proj_rates.csv` | `proj` (0.08 h) | the paper's projection P = I − Z Z⁺ against P₁ = I − [Z, X][Z, X]⁺ for the O processes under `gauss`, `t3`, `exp` errors; nested, H0, n = 1000, 4000 |
| `stress_rates.csv` | `stress` (0.6 h) | unbalanced crossed design (`xcrossed`: round(n^0.4) subjects of unequal size crossed at random with many items; H0, `slope1`, `slope2`, `omit2`; n = 1000, 4000, 16000), weak subject slopes (`s1` ∈ {0, 0.1, 0.25, 0.5, 0.75}, `slope1`, n = 4000), near-zero cluster variance (`d2` ∈ {0, 0.1}, nested H0, n = 1000, 4000), correlated covariates (`xcorr` = 0.5, nested H0 and `slope2`, n = 4000) |
| `lrt_rates.csv` | `lrt` (0.76 h) | on the paper's replicates: the targeted likelihood-ratio test of the omitted term (χ²₁ for x₁², the boundary mixture for a slope), the RESET lack-of-fit test (squares and cubes of the centred fixed-part fitted values, χ²₂) and the paper's CvM tests (indicator and min-p); nested and crossed, H0, `fixed`, `slope1`, `slope2`, n = 250–16000, 2000 replicates |
| `boot_rates.csv` | `boot` (0.55 h in total) | the paper's reference construction against a fully refitted parametric bootstrap (B = 199) for every scale, the min-p rule and the targeted LRT; nested and crossed, `slope1` with slope SD `s1` = 0 (size) and 0.75, n = 250, 1000 (300 replicates), 4000 (100) |
| `localisation.csv` | `localise` | joint decisions of F, O and the O_l on the certified replicates of the main study (5000 per cell), computed from the main study's chunks recomputed after the 2026-10-05 correction (STATISTICS_CORRECTION.md), which the current package reproduces from the seeds: rates of rejection by any level, by the correct level only, by a wrong level only, by several levels, and the sequential reading; see `localisation` in `extraA_lib.jl`. Joint decisions need the p-values of the replicates, so the script needs the chunks of the main study (the `root` argument, by default `data/sims/paper`) and cannot be rerun from the summaries |
| `singular_size.csv` | `scripts/extraA_singular.jl` | sizes of the tests among singular and nonsingular fits at n = 250, 500, 1000 (same source as `localise`, env `PAPER_SIMS`) |
| `provenance.csv` | `analyse` | software and machine of the runs of every study |

(No `rates-with-uncertainty.csv` exists in this project; the Monte Carlo standard errors are the `se`
columns of the rate files.)

## Round-2 additions (2026-10-11)

Referee requests for the Statistical Papers version; outputs in `tables/round2/` (with
`SUMMARY.md`, every number of the round), `data/exp_pro/exact`, `data/exp_pro/factorial`; the tables are copied to `../paper1/tables/` and the
figures to `../paper1/figures/` under new names. Nothing from the earlier runs was modified except the
radon application outputs (`data/exp_pro/application/radon.csv`, `tables/application/radon.tex`,
`plots/application/radon_*`), rewritten by `scripts/application.jl radon` after the model
`state slope` (`lradon ~ 1 + floor + (1 + floor | state) + (1 | county)`) was added to
`APPLICATIONS[:radon]` in `src/application.jl`; the three previous models are reproduced exactly
(the seed is set per model; the previous CSV is kept as `tables/round2/radon-before.csv`).

| study | script | outputs |
|---|---|---|
| exact conditional calibration (Theorem 4) in the simulation designs: H0 and the omitted-slope alternatives of the five designs, n = 250, 1000, 4000, the first 1000 replicates of the paper's seeds, B = 999, ML; Gaussian (the paper's own) and exact-conditional p-values of every O-type process, both statistics, all scales and the min-p rule, with d, r and the singular-fit flag per replicate | `scripts/exact_test.jl` (library `scripts/exact_lib.jl`; 16 workers × 1 thread, 42 min wall for 39,000 replicates) | `data/exp_pro/exact/exact_rates{,_wide}.csv`, `exact_replicates.csv` (d, r, ranks and the singular-fit flag of every replicate), `paper_crosscheck.csv`; `tables/round2/exact-main.tex`, `exact-supplement.tex`, `exact-rates.csv` |
| few-profile factorial scenario: S × I crossed layout with one binary within-subject, within-item factor (56 × 32 and 112 × 64), item slope SD τ ∈ {0, 0.25, 0.5, 0.75}, fitted without the item slope (and the correct model at τ = 0.5), 1000 replicates, B = 999 | `scripts/factorial.jl` (16 workers × 1 thread, 4 min wall for 10,000 replicates) | `data/exp_pro/factorial/factorial_rates.csv`, `tables/round2/factorial.{tex,csv}` |
| radon with four models | `scripts/application.jl radon` (5.5 min with `-t 4`) | `tables/application/radon.tex` → `../paper1/tables/radon-four-models.tex` |
| localisation table from `data/exp_pro/extraA/localisation.csv` | `scripts/localisation_table.jl` | `tables/round2/localisation.{tex,csv}` |
| kb07 standardized projected residuals (R y)_i/(σ̂ √R_ii) of the random-intercept and the maximal zero-correlation ML fits (`projected_residuals` in `src/application.jl`; the normal QQ plot is drawn by `scripts/paper_figures.jl`) | `scripts/kb07_residuals.jl` (2.7 min) | `tables/round2/kb07-residuals.csv` |

```sh
julia +1.12 --project=. scripts/exact_test.jl [run=1] [workers=16] [reps=1000] [reps4000=1000] [chunk=50] [ns=250,1000,4000]   # the tables from the stored rates; run=1 simulates again
julia +1.12 --project=. scripts/factorial.jl [run=1] [workers=16] [reps=1000] [chunk=50] [smoke=1]                              # likewise
julia +1.12 --project=. -t 4 scripts/application.jl radon
julia +1.12 --project=. scripts/localisation_table.jl
julia +1.12 --project=. scripts/kb07_residuals.jl
julia +1.12 --project=. scripts/paper_figures.jl
```

**Exact test** (`scripts/exact_lib.jl`). Every replicate is redrawn from the paper's seed, fitted by ML and
tested by the package exactly as in `run_job`, so the Gaussian p-values are the paper's (checked against
the chunks of the paper run, `data/exp_pro/exact/paper_crosscheck.csv`). With P = I − Z Z⁺ for the fitted model's Z, R the projection onto col[X, Z]^⊥,
r = n − rank[X, Z], d = ‖R y‖/(σ̂ √r) and c_O = σ̂⁻¹(P ê − R y), the b-th secondary mark vector of every
O-type process is replaced by c_O + d √r R ξ_b/‖R ξ_b‖ with the package's own draws ξ_b (ξ₀ of the b-th
pseudo-residual, read from the workspace), the same orderings, absolute scales, statistics and p-value
rules; the primary marks are unchanged. R ξ = P ξ − P X (XᵀPX)⁺ XᵀP ξ with the package's blocked
projection (`project_O`); rank Z from the eigenvalues of ZᵀZ (SPQR's rank is recorded as a check),
rank(P X) from XᵀPX against 10⁻⁹ tr(XᵀX). The statistics are recomputed from the mark matrices with the
package's kernels; as a check the Gaussian marks are recomputed densely too (all replicates at
n ≤ 1000, the first chunk at n = 4000) and reproduce the package's p-values exactly.

**Factorial scenario** (`scripts/factorial.jl`). y = β₀ + β₁ a + b₀ₛ + b₁ₛ a + c₀ᵢ + c₁ᵢ a + ε with
a = (−1)^(s+i), β = (1, 0.2), SD(b₀) = 1, SD(b₁) = 0.5, SD(c₀) = 0.7, SD(c₁) = τ, σ = 1; the seed of
replicate r is `factorial_seed(S, I, τ, r)` (base 20261011), set before the draws b₀, b₁, c₀, c₁, ε, so the
correct-model cell at τ = 0.5 uses the data sets and the Gaussian draws of the omitted-slope cell.
With a binary factor the F ordering has exactly two distinct values and the O_item ordering 2I (recorded
per fit); the vendored package evaluates the repeated design rows consistently (`GOFLMM/VENDORED.md`).

The Lean verification project of the paper's statements is distributed with the paper (`../paper1/Lean`)
and is not part of this repository.

### Numerical conditional-invariance check (30 October 2026)

Run `julia +1.12 --project=. scripts/rewrite_rotation_check.jl` from this repository, then `python3 scripts/rewrite_rotation_table.py` to regenerate the Paper 1 table. The Julia script refuses to overwrite completed results. `data/exp_pro/rewrite_rotation/` retains 200 original ML/REML fits with three rotations each, all 600 comparison rows, optimizer status and source hashes. The two small layouts target residual rank 3 and covariance boundaries; this checks the fitted likelihood identity and numerical refitting accuracy, not a new rejection-rate claim. New non-Gaussian and graph-calibration experiments are separately maintained in `../simulations2/rewrite_validation/` and reported in Paper 2.

Note of 14 November 2026: after the split and renaming of the companion papers these experiments are kept with the papers that report them, `../../paper2/simulations/rewrite_validation/` (projected processes, Paper 2, formerly "Paper 2B") and `../../paper3/simulations/rewrite_validation/` (graph calibration, Paper 3, formerly "Paper 2A"). Those two repositories no longer carry copies of the shared studies described in this file; this directory is their home.

# Round-2 additions (2026-10-11): summary of every number produced

All runs: Apple M2 Ultra (16 performance cores, 64 GB), Julia 1.12.7, the vendored GOFLMM of
2026-10-11 (`GOFLMM/VENDORED.md`), 16 single-threaded worker processes for the embarrassingly
parallel loops. Nothing under `data/sims/paper`, `data/sims/reml`, `data/sims/extraA`,
`data/exp_pro/paper`, `data/exp_pro/extraA`, `tables/paper`, `plots/paper` (existing files) or the
vendored package was modified; the only pre-existing files rewritten are the radon application
outputs (`data/exp_pro/application/radon.csv`, `tables/application/radon.tex`, `plots/application/radon_*`),
as requested, with the previous CSV kept as `tables/round2/radon-before.csv`.

Wall times are collected in Section 9 at the end.

## 1. Exact conditional test in the simulation designs (`scripts/exact_test.jl`, `scripts/exact_lib.jl`)

Construction (per replicate of the paper's seeds, ML fit, the package's own `gof` call with
B = 999 as in `run_job`, so that the Gaussian p-values are the paper's): with P = I − Z Z⁺ for the
random-effect design Z of the fitted model, R the orthogonal projection onto col[X, Z]^⊥,
r = n − rank[X, Z], d = ‖R y‖/(σ̂ √r), ê = y − X β̂, c_O = σ̂⁻¹(P ê − R y) = σ̂⁻¹ P M S y, the b-th
secondary mark vector of every O-type process is replaced by c_O + d √r R ξ_b/‖R ξ_b‖ with the
package's own Gaussian draws ξ_b (= ξ₀ of the b-th pseudo-residual, read from the workspace), the
same orderings, absolute scales, KS/CvM statistics and p-value rules; the primary marks
σ̂⁻¹ P ê = c_O + σ̂⁻¹ R y are unchanged. R ξ = P ξ − P X (XᵀPX)⁺ XᵀP ξ with P applied by the package's
blocked solves (`GOFLMM.project_O`), rank Z from the eigenvalues of ZᵀZ (relative tolerance 1e-10;
SPQR's rank recorded as a check), rank(PX) from the eigenvalues of XᵀPX against 1e-9·tr(XᵀX).
Statistics recomputed from the mark matrices with the package's kernels (`band_part!`, tie-block
indicator sums). Validation built in: the Gaussian secondary marks P(u_b − X β̂_b), u_b = ξ₀_b + Zλ ξ₁_b,
are recomputed densely as well and their p-values compared with the package's (all replicates at
n ≤ 1000, the first chunk of 50 at n = 4000), and the package p-values are compared with the stored
chunks of `data/sims/paper`.

Smoke run (6 replicates × 13 cells × n ∈ {250, 1000}, 4 workers, 84 s): 156 replicates, dense Gaussian
p-values identical to the package's in every cell (max |Δp| = 0), 6720 of 6720 p-values identical to
the stored paper chunks, 0 decisions changed; exact-vs-Gaussian agreement 1.0 in all cells, mean
|p_exact − p_gauss| between 0.003 and 0.023, mean d 0.996–1.004.

### 1b. Full run (13 cells × n ∈ {250, 1000, 4000} × 1000 replicates = 39,000 replicates, 780 jobs of 50, 16 workers)

Wall time 42 min 11 s (2473 s for the jobs, the rest package loading and the summaries; the
summaries alone, rerun afterwards with the final table code, took 37 s). 0 failed replicates.
Outputs: `data/sims/exact/<design>/<hypothesis>/chunk=<c>_n=<n>.jld2` (per-replicate p-values and
diagnostics), `data/exp_pro/exact/exact_rates.csv` (long format, 3360 rows = 1680 cells × 2
calibrations, columns design, hypothesis, n, process, statistic, weights, calibration, rate, reps,
agreement, mean_abs_dp, correlation, mean_d, q05_d, frac_d_below_1, singular, r, dense_mismatch,
validated, α), `exact_rates_wide.csv` (one row per cell), `exact_replicates.csv` (39,000 rows: rep, r,
d, rank_Z, rank_Z_spqr, rank_PX, σ̂, ‖c_O‖, singular, validated, max_dev_gauss, times, status),
`paper_crosscheck.csv`; tables `tables/round2/exact-main.tex` (main text, one page, \scriptsize,
CvM, indicator and min-p as column groups, O/O_1/O_2, n = 250 and 1000, with mean d and the
singular share) and `tables/round2/exact-supplement.tex` (7 tables: one per design, the three-level
design split by hypothesis; all n, both statistics, indicator, c ∈ {1, 2, 10, 100, 1000} and min-p,
with mean d, the 5% quantile of d and the singular share per n), both copied to `../paper1/tables/`;
`tables/round2/exact-rates.csv` (= the long CSV). Both .tex files compile at 372 pt without overfull
boxes (test document with article class, booktabs, multirow, bm).

Checks. (i) Dense Gaussian recomputation (26,650 validated replicates: all at n ≤ 1000 and the first
50 per cell at n = 4000): max |p_dense − p_package| = 0 in every one of the 14 scale/rule columns
of every O-type process. (ii) rank Z from the eigenvalues of ZᵀZ equals SPQR's rank in all 39,000
replicates. (iii) Cross-check against the stored chunks of the paper run (`data/sims/paper`, the
same seeds): 1,680,000 p-values compared (every O-type process, scale column and the min-p rule),
1,679,655 identical; at n = 1000 and n = 4000 all 1,120,000 are bit-identical; at n = 250, 345 of
560,000 (0.06%) differ, in 104 of 13,000 replicates (47% of them singular fits), all in the column
c = 1000 (212 cells) or the min-p rule that inherits it (133), max |Δp| = 0.178, mean |Δp| = 0.0076,
one 5% decision changed (finite/H0). Cause: the vendored package of 2026-10-11 changed
`calculate_n` in `GOFLMM/src/sig_diff_mat.jl` (read-only `git diff` against the committed 2026-10-05
state): the old code returned the largest number of *other* points inside a smoothing window and
selected the prefix-sum kernel (`SigfMat_intercept`, i.e. plain indicator sums) whenever every
window held at most one other point; the new code counts the threshold itself and uses the quintic
band unless every window holds its threshold alone. With c = 1000 at n = 250 the window I/1000 is
narrower than the typical spacing, so in ≈ 0.8% of the replicates the old package used indicator
sums where the new one applies the quintic weight to the single neighbour. The Gaussian p-values
reported here are those of the current package (reproduced exactly by the dense recomputation);
they are the paper's own at n ≥ 1000, and at n = 250 for every column except c = 1000/min-p in
0.8% of the replicates. (`scripts/check_vendored.jl` only tests n = 1000.)

Headline numbers (CvM, α = 0.05, 1000 replicates per cell, Monte Carlo s.e. 0.007 at the nominal level):

Sizes under H0, Gaussian / exact, indicator weights (I) and min-p (D):

| design | n | O (I) | O_1 (I) | O_2 (I) | O_3 (I) | O (D) | O_1 (D) | O_2 (D) | O_3 (D) | agreement O (I/D) | mean d | q05 d | d<1 | sing. |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| one level | 250 | .047/.055 | .047/.055 | | | .049/.051 | .049/.051 | | | .992/.990 | 1.005 | 0.996 | .21 | .278 |
| one level | 1000 | .054/.055 | .054/.055 | | | .048/.043 | .048/.043 | | | .995/.989 | 1.001 | 0.996 | .39 | .031 |
| one level | 4000 | .055/.055 | .055/.055 | | | .057/.055 | .057/.055 | | | .998/.992 | 1.000 | 0.998 | .44 | 0 |
| nested | 250 | .047/.047 | .042/.042 | .042/.040 | | .053/.054 | .033/.030 | .041/.042 | | .992/.995 | 1.009 | 0.978 | .33 | .664 |
| nested | 1000 | .042/.043 | .050/.054 | .038/.039 | | .047/.048 | .045/.048 | .037/.044 | | .995/.997 | 1.001 | 0.987 | .47 | .111 |
| nested | 4000 | .054/.053 | .061/.059 | .044/.043 | | .044/.048 | .050/.050 | .035/.035 | | .999/.996 | 1.000 | 0.993 | .51 | .005 |
| crossed | 250 | .049/.052 | .043/.044 | .049/.051 | | .048/.044 | .038/.040 | .042/.045 | | .995/.996 | 1.004 | 0.992 | .33 | .484 |
| crossed | 1000 | .053/.055 | .061/.063 | .060/.059 | | .044/.047 | .051/.050 | .067/.069 | | .998/.997 | 1.000 | 0.998 | .50 | .019 |
| crossed | 4000 | .046/.045 | .046/.046 | .055/.056 | | .051/.051 | .055/.055 | .060/.058 | | .999/1.000 | 1.000 | 1.000 | .48 | 0 |
| 5 centres | 250 | .052/.056 | .058/.057 | .049/.050 | | .047/.051 | .052/.054 | .058/.055 | | .996/.988 | 1.005 | 0.995 | .21 | .364 |
| 5 centres | 1000 | .037/.038 | .054/.055 | .038/.041 | | .043/.042 | .049/.052 | .050/.049 | | .997/.991 | 1.001 | 0.997 | .36 | .046 |
| 5 centres | 4000 | .048/.051 | .042/.046 | .050/.053 | | .043/.044 | .044/.043 | .059/.052 | | .995/.993 | 1.000 | 0.998 | .44 | 0 |
| three levels | 250 | .055/.049 | .047/.048 | .048/.051 | .047/.047 | .050/.052 | .048/.052 | .059/.058 | .044/.045 | .992/.994 | 1.005 | 0.991 | .30 | .654 |
| three levels | 1000 | .050/.049 | .060/.060 | .061/.059 | .050/.047 | .052/.049 | .058/.056 | .059/.060 | .054/.054 | .999/.995 | 1.000 | 0.995 | .49 | .064 |
| three levels | 4000 | .048/.047 | .060/.062 | .039/.041 | .038/.039 | .038/.041 | .060/.060 | .045/.044 | .031/.031 | .997/.995 | 1.000 | 0.998 | .49 | 0 |

(agreement = share of replicates with the same 5% decision for the O process; d<1 = share of
replicates with d < 1; sing. = share of singular ML fits.) Over all 210 H0 cells (5 designs,
7 scale columns, 2 statistics, all O-type processes) the sizes range 0.033–0.064 (Gaussian) and
0.030–0.065 (exact) at n = 250, mean 0.0490 vs 0.0496; 0.034–0.067 vs 0.033–0.069 at n = 1000 (mean
0.0507 vs 0.0509); 0.031–0.062 vs 0.031–0.064 at n = 4000 (0.0488 vs 0.0488). Over all 1680 cells
the agreement of the 5% decisions is 0.883–1.000 (mean 0.991–0.992 at every n), the mean |Δp| is
0.017 at n = 250, 0.012 at n = 1000, 0.010 at n = 4000 (max 0.10, in the c = 1 columns), and the
largest difference of rejection rates is 0.018 at n = 250 (three/slope 2, O_2, KS, c = 1: 0.211 vs
0.229), 0.049 at n = 1000 and 0.053 at n = 4000 (nested/slope 2, KS, c = 1: exact 0.484 vs Gaussian
0.431), i.e. the exact calibration is never less powerful by more than Monte Carlo error and
slightly more powerful for the widest smoothing window. d is 1.000–1.009 on average in every cell,
its 5% quantile ≥ 0.978 (nested H0, n = 250) and d < 1 in 3–51% of the replicates (it is never below
0.95), so the conditional scale correction is within ±2% even where two thirds of the fits are
singular (nested and three-level H0 at n = 250: 0.664, 0.654).

Power under the omitted-slope alternatives, Gaussian / exact (CvM; I = indicator, D = min-p):

| design | hyp. | n | O (I) | O_1 (I) | O_2 (I) | O (D) | O_1 (D) | O_2 (D) |
|---|---|---|---|---|---|---|---|---|
| one level | slope 1 | 250 | .097/.097 | .097/.097 | | .099/.103 | .099/.103 | |
| one level | slope 1 | 1000 | .144/.147 | .144/.147 | | .217/.217 | .217/.217 | |
| nested | slope 1 | 250 | .063/.063 | .061/.059 | .056/.060 | .079/.077 | .083/.083 | .061/.058 |
| nested | slope 1 | 1000 | .079/.081 | .132/.132 | .069/.066 | .112/.111 | .186/.187 | .073/.069 |
| nested | slope 2 | 250 | .085/.086 | .049/.046 | .164/.165 | .106/.116 | .044/.046 | .194/.194 |
| nested | slope 2 | 1000 | .113/.113 | .064/.060 | .252/.250 | .185/.204 | .058/.057 | .343/.359 |
| crossed | slope 1 | 250 | .051/.052 | .089/.089 | .052/.051 | .056/.059 | .112/.111 | .046/.047 |
| crossed | slope 1 | 1000 | .067/.066 | .221/.221 | .063/.064 | .073/.074 | .299/.292 | .060/.061 |
| crossed | slope 2 | 250 | .061/.060 | .039/.039 | .108/.106 | .055/.052 | .046/.045 | .131/.131 |
| crossed | slope 2 | 1000 | .066/.066 | .047/.046 | .222/.220 | .083/.084 | .048/.043 | .273/.276 |
| 5 centres | slope 1 | 250 | .084/.086 | .078/.082 | .056/.055 | .092/.092 | .097/.101 | .065/.063 |
| 5 centres | slope 1 | 1000 | .104/.102 | .140/.139 | .059/.059 | .166/.161 | .233/.233 | .060/.061 |
| three levels | slope 1 | 250 | .054/.057 | .085/.088 | .059/.064 | .066/.069 | .099/.096 | .072/.073 |
| three levels | slope 1 | 1000 | .072/.073 | .135/.137 | .071/.072 | .077/.080 | .206/.201 | .083/.082 |
| three levels | slope 2 | 250 | .059/.059 | .069/.069 | .189/.194 | .067/.067 | .086/.082 | .224/.219 |
| three levels | slope 2 | 1000 | .072/.076 | .082/.083 | .298/.295 | .091/.087 | .077/.080 | .403/.404 |

(n = 4000 and the KS statistic and the fixed scales are in `exact-supplement.tex` / the CSV; e.g. at
n = 4000, min-p: crossed slope 1 O_1 0.687/0.690, nested slope 2 O_2 0.636/0.666, three slope 2 O_2
0.719/0.733.) r per cell (= n − rank[X, Z], constant over replicates): e.g. n = 250: single 199/223
(H0/slope 1), nested 145/194/149 (H0/slope 1/slope 2), crossed 187/202/202, finite 199/223, three
180/204/184; n = 4000: nested 2320/3119/2399, three 3058/3457/3137.

## 2. Few-profile factorial scenario (`scripts/factorial.jl` → `tables/round2/factorial.{tex,csv}`, `data/exp_pro/factorial/factorial_rates.csv`)

Design as specified: S × I crossed, every pair once, a = (−1)^(s+i), y = 1 + 0.2 a + b₀ₛ + b₁ₛ a +
c₀ᵢ + c₁ᵢ a + ε with SD(b₀) = 1, SD(b₁) = 0.5, SD(c₀) = 0.7, SD(c₁) = τ, σ = 1; layouts 56 × 32
(n = 1792) and 112 × 64 (n = 7168); τ ∈ {0, 0.25, 0.5, 0.75}; fitted model (ML)
`y ~ 1 + a + (1 + a | subj) + (1 | item)`, plus the correct model `(1 + a | item)` at τ = 0.5; 1000
replicates per cell, `gof(GOFLMM.LMM(fm), 1000, SCALES; relative=true, processes=false)`
(B = 999). Seeds: `factorial_seed(S, I, τ, r) = ((20261011·1000 + S)·1000 + I)·10⁸ + round(100τ)·10⁶ + r`,
set with `Random.seed!` before the draws of replicate r in the order b₀, b₁, c₀, c₁, ε (τ = 0 still
draws c₁, so ε is the same across τ); the fit uses no random numbers and the package's secondary
draws follow from the same stream, so the correct-model cell uses the data sets and the Gaussian
draws of the omitted-slope cell at τ = 0.5. 16 workers × 1 thread, 200 jobs of 50 replicates,
217 s of jobs (4 min 12 s wall including package loading and the summary; rerun once with the
degeneracy flag added, 213 s, identical rates in every non-degenerate cell). No failed and no
singular fits (0.000 in every cell). Tie structure checked in every fit: the F ordering has exactly
2 distinct values, O_item 2I (64, 128), O_subj 2S (112, 224).

Degeneracy (verified on one fit, `max KS ≈ 1e-13` over all 200 processes at every scale, and flagged
per replicate in the rerun): the level-specific process of a level whose fitted random part spans
[1, a] is identically zero up to rounding for the primary and every secondary process at every
scale — O_subj in both fitted models, O_item in the correct model — because every weight vector
(indicator or quintic, a function of the ordering value) is constant on the (level, a) cells and
lies in col(Z), so P annihilates it. Their p-values are rank noise (the raw rates in the CSV are
0.003–0.062); the table prints dashes for them.

Rejection rates at α = 0.05 (KS / CvM):

| layout | τ | fitted model | rule | F | O | O_subj | O_item |
|---|---|---|---|---|---|---|---|
| 56×32 | 0 | item slope omitted | I | .049/.049 | .049/.044 | — | .044/.041 |
| | | | D | .049/.049 | .050/.047 | — | .049/.062 |
| 56×32 | 0.25 | item slope omitted | I | .052/.052 | .048/.055 | — | .844/.838 |
| | | | D | .052/.052 | .046/.060 | — | .815/.802 |
| 56×32 | 0.5 | item slope omitted | I | .049/.049 | .065/.076 | — | 1.000/.999 |
| | | | D | .049/.049 | .088/.092 | — | .999/.998 |
| 56×32 | 0.75 | item slope omitted | I | .048/.048 | .082/.107 | — | 1.000/1.000 |
| | | | D | .048/.048 | .133/.153 | — | 1.000/.999 |
| 56×32 | 0.5 | correct | I | .051/.051 | .037/.046 | — | — |
| | | | D | .051/.051 | .039/.046 | — | — |
| 112×64 | 0 | item slope omitted | I | .038/.038 | .055/.045 | — | .051/.051 |
| | | | D | .038/.038 | .043/.046 | — | .046/.044 |
| 112×64 | 0.25 | item slope omitted | I | .044/.044 | .061/.064 | — | .985/.970 |
| | | | D | .044/.044 | .062/.072 | — | .980/.961 |
| 112×64 | 0.5 | item slope omitted | I | .049/.049 | .080/.088 | — | 1.000/1.000 |
| | | | D | .049/.049 | .106/.113 | — | 1.000/1.000 |
| 112×64 | 0.75 | item slope omitted | I | .053/.053 | .108/.137 | — | 1.000/1.000 |
| | | | D | .053/.053 | .160/.184 | — | 1.000/1.000 |
| 112×64 | 0.5 | correct | I | .053/.055 | .039/.047 | — | — |
| | | | D | .053/.053 | .048/.048 | — | — |

(F has the same KS and CvM p-values with I and D because its ordering has two values, so every
finite window degenerates to the indicator weights.) Reading: with the item slope omitted the
item-level test O_item detects τ = 0.5 in 99.8–100% of the replicates and τ = 0.25 in 80–84%
(56 × 32) and 96–99% (112 × 64) with both statistics and both rules, while F stays at its size
(0.038–0.053) and the overall O test reacts weakly (0.065–0.18, increasing with τ and n); under
τ = 0 (correct fit) O_item and O have sizes 0.041–0.062, and the correct model at τ = 0.5 gives
0.037–0.055 for F and O. Mean times per replicate: fit 0.006 s / 0.023 s, test 0.10 s / 0.46 s
(56 × 32 / 112 × 64).

## 3. Radon with a state-slope model (`src/application.jl`, `scripts/application.jl radon`)

The model `"state slope" => lradon ~ 1 + floor + (1 + floor | state) + (1 | county)` was inserted
between `intercepts` and `county slope` in `APPLICATIONS[:radon]`; `julia +1.12 --project=. -t 4
scripts/application.jl radon` (5 min 32 s wall) rewrote `data/exp_pro/application/radon.csv`
(now 128 rows, 4 models), `tables/application/radon.tex` and `plots/application/radon_*`. Check: all
96 rows of the previous CSV (`tables/round2/radon-before.csv`) are reproduced exactly in every column
except the timing columns `t_fit`, `t_gof` (0 differing values; `gof_table` seeds the draws with
`Random.seed!(1)` per model). The table was copied to `../paper1/tables/radon-four-models.tex`
(label `tab:application-radon`, as before).

p-values (KS / CvM, B = 999, n = 12448, ML):

| model | loglik | dof | singular | weights | F | O | O_state | O_county |
|---|---|---|---|---|---|---|---|---|
| intercepts | −17101.18 | 5 | no | indicator | 0.439 / 0.417 | 0.002 / 0.003 | 0.002 / 0.013 | 0.318 / 0.338 |
| | | | | min-p | 0.439 / 0.417 | 0.003 / 0.005 | 0.005 / 0.028 | 0.423 / 0.436 |
| state slope | −17097.08 | 7 | no | indicator | 0.408 / 0.380 | 0.029 / 0.183 | 0.182 / 0.203 | 0.086 / 0.079 |
| | | | | min-p | 0.408 / 0.380 | 0.053 / 0.202 | 0.036 / 0.033 | 0.106 / 0.115 |
| county slope | −17083.73 | 7 | no | indicator | 0.705 / 0.678 | 0.549 / 0.499 | 0.558 / 0.501 | 0.540 / 0.499 |
| | | | | min-p | 0.705 / 0.678 | 0.528 / 0.496 | 0.540 / 0.501 | 0.522 / 0.497 |
| county and state slopes | −17082.36 | 9 | yes | indicator | 0.633 / 0.607 | 0.491 / 0.451 | 0.507 / 0.448 | 0.484 / 0.455 |
| | | | | min-p | 0.633 / 0.607 | 0.477 / 0.450 | 0.485 / 0.453 | 0.474 / 0.452 |

Reading: the state slope alone (log-likelihood gain 4.1 for 2 parameters) does not remove the
misfit of the intercept model: O still rejects with indicator weights (KS 0.029) and O_state with
the data-driven scale (0.036 / 0.033), while the county slope (gain 17.4) brings every p-value above
0.49; the state slope added on top of the county slope gains 1.4 and the fit is singular.

## 4. Localisation rates (`scripts/localisation_table.jl` → `tables/round2/localisation.{tex,csv}`)

Source: `data/exp_pro/extraA/localisation.csv`, produced by `localisation(root)` in
`scripts/extraA_lib.jl` from the per-replicate results of the main study (5000 replicates,
CvM statistic, α = 0.05, weights `indicator` and `minp`). Definitions (per replicate; F, O, O_l
rejections are `p ≤ 0.05`):

* `F`, `O`, `O1`, `O2`: marginal rejection rates.
* `anyOl`: at least one O_l rejects.
* target levels: slope1 → {1}; slope2 → {2}; slopes → {1, 2}; H0, fixed, omit2, omit3 → none.
  `correct` = some target level rejects; `wrong` = some non-target level rejects.
* `correct_only` = correct ∧ ¬wrong; `wrong_only` = wrong ∧ ¬correct; `several` = at least two
  levels reject (for the two-level designs: both). Under `slopes` every level is a target, so
  `wrong_only` = 0 and `correct_only` = anyOl; under H0, fixed and omit2 no level is a target, so
  `correct_only` = 0 and `wrong_only` = anyOl (under omit2 only O_1 exists).
* sequential reading: `seq_fixed` = F rejects (whatever O does); `seq_random` = ¬F ∧ O;
  `seq_level_correct` = seq_random ∧ correct; `seq_level_wrong` = seq_random ∧ wrong ∧ ¬correct;
  `seq_none` = ¬F ∧ ¬O. The remainder seq_random − seq_level_correct − seq_level_wrong is
  "O rejects, no level rejects" (`seq_O_only` in the CSV; omitted from the table).

Headline numbers (CvM, min-p; indicator in parentheses):

| design | hyp. | n | any O_l | correct only | wrong only | both | seq: F | O, correct | O, wrong | none |
|---|---|---|---|---|---|---|---|---|---|---|
| nested | H0 | 1000 | .088 (.088) | 0 | .088 (.088) | .002 (.001) | .052 (.052) | 0 | .009 (.007) | .902 (.902) |
| nested | H0 | 4000 | .090 (.104) | 0 | .090 (.104) | .002 (.003) | .053 (.052) | 0 | .010 (.007) | .901 (.897) |
| nested | H0 | 16000 | .094 (.102) | 0 | .094 (.102) | .004 (.003) | .042 (.045) | 0 | .009 (.005) | .913 (.909) |
| nested | slope1 | 1000 | .228 (.170) | .160 (.106) | .055 (.056) | .013 (.008) | .055 (.053) | .054 (.019) | .008 (.006) | .835 (.869) |
| nested | slope1 | 4000 | .533 (.311) | .456 (.244) | .036 (.047) | .042 (.020) | .055 (.051) | .234 (.060) | .010 (.006) | .654 (.812) |
| nested | slope1 | 16000 | .983 (.843) | .886 (.772) | .001 (.008) | .096 (.063) | .044 (.046) | .807 (.376) | 0 (.002) | .145 (.547) |
| nested | slope2 | 1000 | .363 (.294) | .301 (.232) | .036 (.047) | .026 (.015) | .053 (.053) | .125 (.055) | .009 (.005) | .773 (.835) |
| nested | slope2 | 4000 | .657 (.482) | .591 (.418) | .019 (.035) | .046 (.030) | .054 (.054) | .359 (.133) | .005 (.006) | .552 (.757) |
| nested | slope2 | 16000 | .986 (.903) | .901 (.830) | 0 (.006) | .084 (.067) | .045 (.043) | .882 (.566) | 0 (.002) | .071 (.367) |
| crossed | H0 | 1000 | .101 (.097) | 0 | .101 (.097) | .002 (.003) | .042 (.046) | 0 | .005 (.004) | .915 (.908) |
| crossed | H0 | 4000 | .100 (.094) | 0 | .100 (.094) | .003 (.002) | .055 (.052) | 0 | .006 (.007) | .900 (.903) |
| crossed | H0 | 16000 | .099 (.097) | 0 | .099 (.097) | .002 (.002) | .054 (.054) | 0 | .005 (.004) | .898 (.900) |
| crossed | slope1 | 1000 | .329 (.253) | .278 (.200) | .035 (.041) | .016 (.012) | .050 (.051) | .035 (.020) | .002 (.002) | .886 (.894) |
| crossed | slope1 | 4000 | .702 (.529) | .651 (.479) | .013 (.027) | .037 (.024) | .050 (.052) | .134 (.072) | .001 (.002) | .795 (.838) |
| crossed | slope1 | 16000 | .981 (.921) | .933 (.870) | .001 (.006) | .047 (.045) | .055 (.053) | .409 (.260) | 0 (0) | .535 (.680) |
| crossed | slope2 | 1000 | .318 (.259) | .268 (.211) | .035 (.039) | .014 (.010) | .043 (.049) | .040 (.022) | .003 (.002) | .885 (.890) |
| crossed | slope2 | 4000 | .721 (.551) | .674 (.503) | .016 (.023) | .031 (.025) | .053 (.054) | .134 (.079) | .001 (.001) | .796 (.835) |
| crossed | slope2 | 16000 | .983 (.916) | .933 (.864) | .001 (.005) | .049 (.047) | .053 (.049) | .414 (.255) | 0 (0) | .532 (.688) |

Under H0 "any O_l rejects" is 0.088–0.104 (two level tests at 5% each, nearly independent). Under
the omitted-slope alternatives the correct level alone is attributed in 0.16–0.93 (min-p) of the
replicates while a wrong level alone rejects in at most 0.056 (nested, slope 1, n = 1000) and
decreases with n. The table (72 cells, both rules, with the `fixed`, `slopes` and `omit2` rows) is
`tables/round2/localisation.tex` (one page, \scriptsize), copied to `../paper1/tables/localisation.tex`.

## 5. Numbers from the existing sensitivity studies (no new runs)

Column semantics relied on (all from `scripts/extraA_lib.jl`, functions `extra_rates`,
`boot_rates`, `comparator_rates`):

* `mult_rates.csv` (study `mult`, `run_tests_job`): `rate` = share of `p ≤ 0.05` per `cell`, `weights`,
  `process`, `statistic`; `multiplier` = `gaussian` (the paper's secondary processes
  Xβ̂ + σ̂ V̂^{1/2} ξ, ξ ~ N(0, I)) or `rademacher` (the wild-bootstrap construction of the 2023
  paper: Xβ̂ + V̂^{1/2}(R ⊙ V̂^{−1/2} ê) with independent random signs R; `gof(…; multiplier=:rademacher)`);
  `dist` = `gauss`, `t3` (errors Student t₃ scaled to unit variance) or `exp` (centred standard
  exponential), applied to the errors only (the random effects stay Gaussian); H0 (the fitted
  model is correct), 1000 replicates (400 at n = 16000), seed `EXTRA_SEED = 20261008` per
  replicate, the same data for both multipliers; `singular` = share of singular fits.
* `boot_rates.csv` (study `boot`, `run_boot_job`): hypothesis `slope1` (the subject slope omitted
  from the fit) with data generated with slope SD `s1` = 0 (the fitted model is then correct: a
  size) or 0.75 (the paper's alternative); `rej_secondary` = share of `p ≤ 0.05` with the paper's
  reference construction (B = 999); `rej_boot` = share with the fully refitted parametric bootstrap
  (B = 199 draws from the fitted model at the original estimates, `simulate!` + `refit!`, all
  statistics recomputed on the refit, min-p recombined over the bootstrap statistics);
  `agreement` = share of replicates with the same 5% decision; `mean_abs_diff` = mean
  |p_secondary − p_boot|; `correlation` = Pearson correlation of the two p-values; the row
  `process = LRT, weights = lrt` is the targeted likelihood-ratio test of the omitted slope with the
  0.5χ²₁ + 0.5χ²₂ reference (`rej_secondary`) and its bootstrap calibration (`rej_boot`);
  300 replicates at n = 250 and 1000, 100 at n = 4000 (the paper's seeds and data sets).
* `lrt_rates.csv` (study `lrt`, `run_comparator_job`, the paper's replicates and data sets,
  2000 per cell): `rej_reset` = share of `p_reset ≤ 0.05`, where the RESET test augments the fitted
  (reduced) model by the squares and cubes of the centred fixed-part fitted values
  η = Xβ̂ − mean (columns `eta2`, `eta3`), refits by ML and refers 2(ℓ_aug − ℓ_red) (clamped at 0)
  to χ²₂; `rej_lrt_mix` = the targeted LRT of the omitted term (x₁² for `fixed`: χ²₁; the omitted
  slope for `slope1`/`slope2`: 0.5χ²₁ + 0.5χ²₂); `rej_F_ind`, `rej_F_minp`, `rej_O_ind`, … = the paper's
  CvM tests with indicator weights and the min-p rule on the same replicates.

### 5a. Multiplier construction under non-Gaussian errors (CvM, null rejection rates, O-type processes, G = Gaussian draws / R = Rademacher)

| design | n | errors | rule | O G / R | O_1 G / R | O_2 G / R | reps | sing. |
|---|---|---|---|---|---|---|---|---|
| nested | 1000 | gauss | indicator | 0.052 / 0.067 | 0.066 / 0.088 | 0.050 / 0.054 | 1000 | 0.127 |
| nested | 1000 | gauss | minp | 0.050 / 0.049 | 0.059 / 0.063 | 0.059 / 0.058 | 1000 | 0.127 |
| nested | 1000 | t3 | indicator | 0.057 / 0.052 | 0.046 / 0.061 | 0.046 / 0.050 | 1000 | 0.213 |
| nested | 1000 | t3 | minp | 0.112 / 0.057 | 0.073 / 0.046 | 0.054 / 0.037 | 1000 | 0.213 |
| nested | 1000 | exp | indicator | 0.057 / 0.070 | 0.046 / 0.072 | 0.048 / 0.052 | 1000 | 0.148 |
| nested | 1000 | exp | minp | 0.079 / 0.061 | 0.074 / 0.052 | 0.060 / 0.055 | 1000 | 0.148 |
| nested | 4000 | gauss | indicator | 0.050 / 0.064 | 0.053 / 0.073 | 0.052 / 0.057 | 1000 | 0.000 |
| nested | 4000 | gauss | minp | 0.047 / 0.051 | 0.045 / 0.057 | 0.062 / 0.054 | 1000 | 0.000 |
| nested | 4000 | t3 | indicator | 0.071 / 0.077 | 0.030 / 0.061 | 0.054 / 0.058 | 1000 | 0.079 |
| nested | 4000 | t3 | minp | 0.144 / 0.055 | 0.074 / 0.058 | 0.064 / 0.054 | 1000 | 0.079 |
| nested | 4000 | exp | indicator | 0.055 / 0.065 | 0.037 / 0.055 | 0.050 / 0.054 | 1000 | 0.011 |
| nested | 4000 | exp | minp | 0.098 / 0.055 | 0.060 / 0.045 | 0.062 / 0.054 | 1000 | 0.011 |
| nested | 16000 | t3 | indicator | 0.102 / 0.105 | 0.035 / 0.072 | 0.050 / 0.045 | 400 | 0.028 |
| nested | 16000 | t3 | minp | 0.205 / 0.092 | 0.060 / 0.060 | 0.068 / 0.035 | 400 | 0.028 |
| nested | 16000 | exp | indicator | 0.077 / 0.095 | 0.045 / 0.068 | 0.040 / 0.043 | 400 | 0.000 |
| nested | 16000 | exp | minp | 0.185 / 0.098 | 0.060 / 0.055 | 0.058 / 0.037 | 400 | 0.000 |
| crossed | 1000 | gauss | indicator | 0.045 / 0.040 | 0.062 / 0.072 | 0.048 / 0.051 | 1000 | 0.013 |
| crossed | 1000 | gauss | minp | 0.049 / 0.040 | 0.061 / 0.060 | 0.046 / 0.046 | 1000 | 0.013 |
| crossed | 1000 | t3 | indicator | 0.048 / 0.044 | 0.057 / 0.047 | 0.059 / 0.054 | 1000 | 0.036 |
| crossed | 1000 | t3 | minp | 0.070 / 0.046 | 0.053 / 0.052 | 0.046 / 0.045 | 1000 | 0.036 |
| crossed | 1000 | exp | indicator | 0.048 / 0.046 | 0.038 / 0.041 | 0.047 / 0.057 | 1000 | 0.022 |
| crossed | 1000 | exp | minp | 0.053 / 0.042 | 0.043 / 0.045 | 0.058 / 0.055 | 1000 | 0.022 |
| crossed | 4000 | gauss | indicator | 0.051 / 0.049 | 0.044 / 0.052 | 0.040 / 0.043 | 1000 | 0.000 |
| crossed | 4000 | gauss | minp | 0.048 / 0.045 | 0.043 / 0.044 | 0.034 / 0.035 | 1000 | 0.000 |
| crossed | 4000 | t3 | indicator | 0.047 / 0.042 | 0.052 / 0.050 | 0.064 / 0.059 | 1000 | 0.000 |
| crossed | 4000 | t3 | minp | 0.050 / 0.037 | 0.057 / 0.049 | 0.075 / 0.060 | 1000 | 0.000 |
| crossed | 4000 | exp | indicator | 0.056 / 0.056 | 0.046 / 0.049 | 0.060 / 0.060 | 1000 | 0.000 |
| crossed | 4000 | exp | minp | 0.048 / 0.045 | 0.054 / 0.053 | 0.045 / 0.045 | 1000 | 0.000 |

F (CvM) is between 0.035 and 0.065 under both constructions in every cell (e.g. nested, t3, n = 16000:
0.040 G / 0.045 R indicator, 0.045 / 0.043 min-p). Reading: with Gaussian draws the only
systematic distortion under non-Gaussian errors is the min-p O test in the nested design (0.112,
0.144, 0.205 for t₃ and 0.079, 0.098, 0.185 for exponential errors at n = 1000, 4000, 16000); the
Rademacher multiplier removes it (0.057, 0.055, 0.092 and 0.061, 0.055, 0.098), i.e. the
multiplier construction of the 2023 paper is more robust for the min-p O process in the nested
design, at the price of a mild inflation of the indicator-weight O_1 test under Gaussian errors
(0.088 and 0.073 at n = 1000 and 4000 versus 0.066 and 0.053). In the crossed design both
constructions are within Monte Carlo error of 0.05 everywhere (max 0.075 G / 0.060 R).

### 5b. Reference construction vs fully refitted parametric bootstrap (CvM; `s1 = 0`: size, `s1 = 0.75`: the omitted-subject-slope alternative)

| design | s1 | n | reps | process | rule | rej_secondary | rej_boot | agreement | mean abs diff |
|---|---|---|---|---|---|---|---|---|---|
| nested | 0.0 | 250 | 300 | O | indicator | 0.050 | 0.020 | 0.963 | 0.054 |
| nested | 0.0 | 250 | 300 | O | minp | 0.050 | 0.017 | 0.967 | 0.066 |
| nested | 0.0 | 250 | 300 | O_1 | indicator | 0.053 | 0.047 | 0.987 | 0.029 |
| nested | 0.0 | 250 | 300 | O_1 | minp | 0.050 | 0.033 | 0.970 | 0.035 |
| nested | 0.0 | 250 | 300 | O_2 | indicator | 0.040 | 0.017 | 0.970 | 0.068 |
| nested | 0.0 | 250 | 300 | O_2 | minp | 0.037 | 0.010 | 0.967 | 0.076 |
| nested | 0.0 | 1000 | 300 | O | indicator | 0.040 | 0.033 | 0.993 | 0.029 |
| nested | 0.0 | 1000 | 300 | O | minp | 0.043 | 0.027 | 0.983 | 0.039 |
| nested | 0.0 | 1000 | 300 | O_1 | indicator | 0.050 | 0.047 | 0.977 | 0.025 |
| nested | 0.0 | 1000 | 300 | O_1 | minp | 0.057 | 0.053 | 0.983 | 0.031 |
| nested | 0.0 | 1000 | 300 | O_2 | indicator | 0.053 | 0.033 | 0.980 | 0.033 |
| nested | 0.0 | 1000 | 300 | O_2 | minp | 0.053 | 0.023 | 0.970 | 0.048 |
| nested | 0.0 | 4000 | 100 | O | indicator | 0.050 | 0.040 | 0.990 | 0.023 |
| nested | 0.0 | 4000 | 100 | O | minp | 0.070 | 0.040 | 0.970 | 0.035 |
| nested | 0.0 | 4000 | 100 | O_1 | indicator | 0.050 | 0.050 | 1.000 | 0.025 |
| nested | 0.0 | 4000 | 100 | O_1 | minp | 0.050 | 0.060 | 0.990 | 0.028 |
| nested | 0.0 | 4000 | 100 | O_2 | indicator | 0.050 | 0.030 | 0.980 | 0.027 |
| nested | 0.0 | 4000 | 100 | O_2 | minp | 0.020 | 0.020 | 1.000 | 0.032 |
| nested | 0.75 | 250 | 300 | O | indicator | 0.067 | 0.040 | 0.973 | 0.051 |
| nested | 0.75 | 250 | 300 | O | minp | 0.080 | 0.050 | 0.963 | 0.067 |
| nested | 0.75 | 250 | 300 | O_1 | indicator | 0.070 | 0.053 | 0.977 | 0.031 |
| nested | 0.75 | 250 | 300 | O_1 | minp | 0.080 | 0.067 | 0.980 | 0.041 |
| nested | 0.75 | 1000 | 300 | O | indicator | 0.100 | 0.063 | 0.957 | 0.030 |
| nested | 0.75 | 1000 | 300 | O | minp | 0.103 | 0.057 | 0.947 | 0.037 |
| nested | 0.75 | 1000 | 300 | O_1 | indicator | 0.110 | 0.110 | 0.960 | 0.024 |
| nested | 0.75 | 1000 | 300 | O_1 | minp | 0.180 | 0.160 | 0.940 | 0.030 |
| nested | 0.75 | 4000 | 100 | O | indicator | 0.170 | 0.160 | 0.970 | 0.023 |
| nested | 0.75 | 4000 | 100 | O | minp | 0.320 | 0.280 | 0.940 | 0.030 |
| nested | 0.75 | 4000 | 100 | O_1 | indicator | 0.190 | 0.190 | 0.980 | 0.026 |
| nested | 0.75 | 4000 | 100 | O_1 | minp | 0.430 | 0.390 | 0.900 | 0.023 |
| crossed | 0.0 | 250 | 300 | O | indicator | 0.063 | 0.063 | 0.980 | 0.026 |
| crossed | 0.0 | 250 | 300 | O | minp | 0.057 | 0.060 | 0.983 | 0.034 |
| crossed | 0.0 | 250 | 300 | O_1 | indicator | 0.053 | 0.050 | 0.970 | 0.035 |
| crossed | 0.0 | 250 | 300 | O_1 | minp | 0.057 | 0.037 | 0.973 | 0.048 |
| crossed | 0.0 | 250 | 300 | O_2 | indicator | 0.057 | 0.037 | 0.973 | 0.044 |
| crossed | 0.0 | 250 | 300 | O_2 | minp | 0.043 | 0.020 | 0.963 | 0.054 |
| crossed | 0.0 | 1000 | 300 | O | indicator | 0.033 | 0.037 | 0.997 | 0.024 |
| crossed | 0.0 | 1000 | 300 | O | minp | 0.033 | 0.053 | 0.973 | 0.030 |
| crossed | 0.0 | 1000 | 300 | O_1 | indicator | 0.053 | 0.050 | 0.990 | 0.025 |
| crossed | 0.0 | 1000 | 300 | O_1 | minp | 0.037 | 0.027 | 0.990 | 0.036 |
| crossed | 0.0 | 1000 | 300 | O_2 | indicator | 0.057 | 0.047 | 0.977 | 0.030 |
| crossed | 0.0 | 1000 | 300 | O_2 | minp | 0.063 | 0.033 | 0.970 | 0.040 |
| crossed | 0.0 | 4000 | 100 | O | indicator | 0.040 | 0.040 | 1.000 | 0.023 |
| crossed | 0.0 | 4000 | 100 | O | minp | 0.070 | 0.080 | 0.990 | 0.031 |
| crossed | 0.0 | 4000 | 100 | O_1 | indicator | 0.090 | 0.070 | 0.980 | 0.027 |
| crossed | 0.0 | 4000 | 100 | O_1 | minp | 0.030 | 0.050 | 0.980 | 0.034 |
| crossed | 0.0 | 4000 | 100 | O_2 | indicator | 0.070 | 0.060 | 0.990 | 0.025 |
| crossed | 0.0 | 4000 | 100 | O_2 | minp | 0.040 | 0.050 | 0.990 | 0.036 |
| crossed | 0.75 | 250 | 300 | O_1 | indicator | 0.090 | 0.070 | 0.973 | 0.037 |
| crossed | 0.75 | 250 | 300 | O_1 | minp | 0.120 | 0.073 | 0.927 | 0.048 |
| crossed | 0.75 | 1000 | 300 | O_1 | indicator | 0.233 | 0.207 | 0.947 | 0.026 |
| crossed | 0.75 | 1000 | 300 | O_1 | minp | 0.307 | 0.263 | 0.937 | 0.033 |
| crossed | 0.75 | 4000 | 100 | O_1 | indicator | 0.530 | 0.490 | 0.940 | 0.015 |
| crossed | 0.75 | 4000 | 100 | O_1 | minp | 0.640 | 0.580 | 0.900 | 0.019 |

F: agreement 0.977–1.000, mean |Δp| 0.022–0.030 in every cell (rates 0.02–0.06 for both). The
targeted LRT (0.5χ²₁ + 0.5χ²₂ versus its bootstrap): size 0.057/0.060 (nested, n = 250), 0.060/0.060
(1000), 0.100/0.090 (4000); 0.033/0.060, 0.030/0.043, 0.030/0.040 (crossed); power 0.257/0.267,
0.650/0.670, 1.000/1.000 (nested), 0.290/0.340, 0.927/0.940, 1.000/1.000 (crossed). Reading: the
two calibrations agree in 90–100% of the 5% decisions with mean |Δp| 0.015–0.077; the largest
disagreements are the O and O_2 processes of the nested design at n = 250 (agreement 0.963–0.970,
bootstrap rates 0.010–0.020 against 0.037–0.050), where half the fits are singular
(`singular` 0.49–0.51) and the bootstrap refits are singular in 74%; elsewhere the rates differ by
at most 0.06 with 100–300 replicates (Monte Carlo s.e. 0.013–0.05).

### 5c. RESET (CvM paper tests on the same 2000 replicates; `rej_lrt` = the targeted LRT of x₁², χ²₁)

| design | hypothesis | n | rej_reset | rej_F_ind | rej_F_minp | rej_lrt (targeted) | rej_O_ind | rej_O_minp |
|---|---|---|---|---|---|---|---|---|
| nested | H0 | 250 | 0.050 | 0.052 | 0.044 | 0.056 | 0.048 | 0.054 |
| nested | H0 | 1000 | 0.051 | 0.050 | 0.048 | 0.042 | 0.054 | 0.057 |
| nested | H0 | 4000 | 0.053 | 0.048 | 0.054 | 0.054 | 0.052 | 0.050 |
| nested | H0 | 16000 | 0.039 | 0.042 | 0.034 | 0.054 | 0.046 | 0.047 |
| nested | fixed | 250 | 0.101 | 0.087 | 0.089 | 0.189 | 0.051 | 0.058 |
| nested | fixed | 1000 | 0.209 | 0.215 | 0.206 | 0.525 | 0.049 | 0.069 |
| nested | fixed | 4000 | 0.681 | 0.670 | 0.650 | 0.985 | 0.059 | 0.088 |
| nested | fixed | 16000 | 1.000 | 0.999 | 0.998 | 1.000 | 0.098 | 0.282 |
| crossed | H0 | 250 | 0.066 | 0.054 | 0.051 | 0.060 | 0.050 | 0.051 |
| crossed | H0 | 1000 | 0.053 | 0.038 | 0.035 | 0.057 | 0.052 | 0.046 |
| crossed | H0 | 4000 | 0.048 | 0.047 | 0.053 | 0.056 | 0.047 | 0.048 |
| crossed | H0 | 16000 | 0.054 | 0.059 | 0.056 | 0.052 | 0.053 | 0.057 |
| crossed | fixed | 250 | 0.104 | 0.093 | 0.076 | 0.186 | 0.049 | 0.049 |
| crossed | fixed | 1000 | 0.266 | 0.193 | 0.161 | 0.603 | 0.054 | 0.056 |
| crossed | fixed | 4000 | 0.785 | 0.595 | 0.538 | 0.997 | 0.065 | 0.075 |
| crossed | fixed | 16000 | 1.000 | 0.993 | 0.989 | 1.000 | 0.103 | 0.141 |

Under the omitted-slope alternatives RESET stays at its size (0.040–0.066 in all 16 cells) while
the targeted LRT and the O_l tests react (e.g. crossed, slope 1, n = 4000: RESET 0.051, F 0.053,
O_1 min-p 0.692, LRT 1.000). Reading: RESET (χ²₂ on η², η³) has the same size as F and, for the
quadratic omission x₁², power equal to F's in the nested design (0.209 vs 0.215/0.206 at n = 1000,
0.681 vs 0.670/0.650 at 4000) and higher in the crossed design (0.266 vs 0.193/0.161, 0.785 vs
0.595/0.538), both far below the targeted LRT (0.525–0.603 at n = 1000); the O tests do not react to
the fixed-part omission at these n (0.049–0.088).

## 6. Supplement figures with tick labels 250, 1000, 4000, 16000 (`scripts/plot_supplement_figures.py`)

The supplement includes three figures (`grep includegraphics sections/simulation-supplement.tex`):
`figures/simulation-full-CvM.pdf`, `figures/simulation-full-KS.pdf`, `figures/simulation-adaptive-CvM.pdf`
(x ticks 250, 2k, 16k). They were not produced by `src/plots.jl`/`scripts/analyse.jl` (whose Makie
figures `plots/paper/power_*`, `size_*`, `scales_*` are not included by the paper) but by
`paper1_B/scripts/summarise_results.py`, function `plot_overview` (matplotlib; the same generator
family as the main figure's `plot_compact.py`). The application figures `kb07_intercepts_{indicator,minp}.pdf`
have fitted values on the x axis and are unaffected; `sensitivity-*.pdf` in `../paper1/figures` are not included
by any section. `plot_overview` was ported to `scripts/plot_supplement_figures.py` with the only
change `set_xticks([250, 1000, 4000, 16000])` and run on `data/exp_pro/paper/rejection_rates.csv`
(the source of the regenerated main figure; 1440 + 1440 + 720 rates, all with 5000 replicates and
0 failures asserted). Run time 18 s (`../paper1_B/.venv/bin/python`).

| old (kept) | new |
|---|---|
| ../paper1/figures/simulation-full-CvM.{pdf,png} | plots/paper/simulation-full-CvM-ticks.{pdf,png,json} → ../paper1/figures/simulation-full-CvM-ticks.{pdf,png,json} |
| ../paper1/figures/simulation-full-KS.{pdf,png} | plots/paper/simulation-full-KS-ticks.{pdf,png,json} → ../paper1/figures/simulation-full-KS-ticks.{pdf,png,json} |
| ../paper1/figures/simulation-adaptive-CvM.{pdf,png} | plots/paper/simulation-adaptive-CvM-ticks.{pdf,png,json} → ../paper1/figures/simulation-adaptive-CvM-ticks.{pdf,png,json} |

(The main figure `simulation-main-CvM.*` was already regenerated with these ticks on 2026-10-11 by
`scripts/plot_main_figure.py`.) To use them, change the three `\includegraphics` file names in
`sections/simulation-supplement.tex` (lines 113, 122, 153) to the `-ticks` names.

## 7. README

`README.md`: the title line now reads "several levels of random effects"; new sections "Sensitivity and
stress studies (2026-10-08/09)" (scripts `extraA.jl`, `extraA_lib.jl`, `extraA_singular.jl`, one line per
CSV of `data/exp_pro/extraA/`; no `rates-with-uncertainty.csv` exists) and "Round-2 additions
(2026-10-11)" (the scripts of this round with their commands, outputs and wall times, the exact-test
and factorial constructions), and the line that the Lean verification project is distributed with the
paper (`../paper1/Lean`) and is not part of this repository.

Files written in this round (all new names; nothing in `tables/paper`, `tables/application` except the
rewritten radon table, `plots/paper` existing files, `data/sims/paper`, `data/sims/reml`, `data/sims/extraA`,
`data/exp_pro/paper`, `data/exp_pro/extraA` or `GOFLMM/` was touched):
`scripts/exact_test.jl`, `scripts/exact_lib.jl`, `scripts/factorial.jl`, `scripts/localisation_table.jl`,
`scripts/kb07_residuals.jl`, `scripts/plot_supplement_figures.py`; `src/application.jl` (radon model added);
`data/sims/exact/`, `data/sims/factorial/`, `data/exp_pro/exact/*.csv`, `data/exp_pro/factorial/factorial_rates.csv`;
`tables/round2/{SUMMARY.md, exact-main.tex, exact-supplement.tex, exact-rates.csv, factorial.tex, factorial.csv,
localisation.tex, localisation.csv, kb07-residuals.csv, radon-before.csv}`; `plots/paper/simulation-*-ticks.*`,
`plots/application/kb07_intercepts_qq.{pdf,png}`; copies `../paper1/tables/{exact-main, exact-supplement,
factorial, localisation, radon-four-models}.tex`, `../paper1/figures/{simulation-full-CvM, simulation-full-KS,
simulation-adaptive-CvM}-ticks.{pdf,png,json}`, `../paper1/figures/kb07-intercepts-qq.{pdf,png}`.
Note: `exact-supplement.tex` refers to `Table~\ref{tab:exact-simulation}` of `exact-main.tex`; if the two
go into different documents the reference needs `xr` (the supplement preamble loads `xr-hyper`).

## 8. kb07 standardized projected residuals (`scripts/kb07_residuals.jl` → `tables/round2/kb07-residuals.csv`)

e_i = (R y)_i / (σ̂ √R_ii), R the dense orthogonal projection onto col[X, Z]^⊥ of the ML fit
(n = 1789; R from the SVD of [X, Z] in the package's observation order), standard-normal reference.

| model | rank[X,Z] | r | d | mean | sd | skewness | excess kurtosis | share beyond ±3 | max abs | R_ii range |
|---|---|---|---|---|---|---|---|---|---|---|
| intercepts | 94 | 1695 | 1.0021 | 0.0000 | 1.0021 | 0.444 | 0.236 | 0.0056 (10 of 1789) | 3.89 | [0.9463, 0.9475] |
| maximal, zero correlations (singular) | 640 | 1149 | 1.0049 | 0.0000 | 1.0052 | 0.278 | 0.363 | 0.0067 (12 of 1789) | 3.66 | [0.5714, 0.6429] |

Quantiles (empirical / standard normal):

| model | 1% | 5% | 25% | 50% | 75% | 95% | 99% |
|---|---|---|---|---|---|---|---|
| normal | −2.326 | −1.645 | −0.674 | 0.000 | 0.674 | 1.645 | 2.326 |
| intercepts | −1.947 | −1.541 | −0.707 | −0.058 | 0.588 | 1.850 | 2.596 |
| maximal, zero correlations | −2.200 | −1.541 | −0.676 | −0.048 | 0.611 | 1.735 | 2.678 |

Reading: the projected residuals are mildly right-skewed (skewness 0.44 for the intercept model,
0.28 for the maximal model, excess kurtosis 0.24 and 0.36): the lower tail is lighter than Gaussian
(1% quantile −1.95 vs −2.33) and the upper tail heavier (99% quantile 2.60 vs 2.33), the share
beyond ±3 (0.56%, 0.67%) is about twice the normal 0.27%, and the median is slightly negative.
The normal QQ plot (`plots/application/kb07_intercepts_qq.{pdf,png}`, copied to
`../paper1/figures/kb07-intercepts-qq.{pdf,png}`) shows a smooth convex departure in both tails,
consistent with a log-transformed response-time distribution that is still right-skewed; no gross
outliers (max |e| = 3.9). R_ii is nearly constant (0.946–0.948) in the intercept model and varies
between 0.571 and 0.643 in the maximal model (8 factor-cell coefficients per subject and item).

## 9. Wall times (all on the 16-core M2 Ultra; budget 2.5 h)

| run | command | wall time |
|---|---|---|
| exact test, smoke (6 replicates, n = 250 and 1000, 4 workers) | `scripts/exact_test.jl workers=4 reps=6 chunk=3 ns=250,1000 root=exact_smoke` | 84 s (×2, deleted afterwards) |
| exact test, full (39,000 replicates) | `scripts/exact_test.jl workers=16` | 42 min 11 s (jobs 2473 s = 41.2 min; summaries rerun 37 s) |
| factorial, smoke (4 replicates, 2 workers) | `scripts/factorial.jl smoke=1 workers=2` | 4 min 4 s (deleted afterwards) |
| factorial, full (10,000 replicates) | `scripts/factorial.jl workers=16` | 4 min 12 s (jobs 217 s); rerun with the degeneracy flag 4 min 7 s (jobs 213 s), identical rates |
| radon application (4 models, 4 threads) | `scripts/application.jl radon` | 5 min 32 s |
| kb07 residuals and QQ plot | `scripts/kb07_residuals.jl` | 2 min 41 s (run three times for the plot title) |
| localisation table | `scripts/localisation_table.jl` | 5 s |
| supplement figures | `scripts/plot_supplement_figures.py` | 18 s |
| exploratory probes (API check at n = 1000/4000, profile of one replicate) | scratch scripts | 36 s + 40 s |

Total ≈ 1 h 10 min of wall time on the machine (the exact run, the radon run, the kb07 scripts and the
factorial smoke test overlapped for about 10 minutes); the summed CPU time of the two large runs is
8.4 h (exact: 24,511 s user, factorial: 3,550 s).


# Proof map: manuscript statements → Lean

Current rewrite (2 November 2026): numerical theorem references in the historical sections below may belong to earlier versions. Use `../statement-map.md` and the supplement guide for the current numbering. Existing Lean theorem source is unchanged by this editorial reorganisation. Revision of 11 November 2026: main-text Theorem 8 (`thm:consistency-main`) is now a finite-sample power bound for the exact tests. Its supplement proof (`lem:exact-secondary-moment`, `thm:exact-power` and `cor:exact-consistency`) had a written proof only until 15 November 2026; it is now formalised in the extension `exactpower/` (namespace `EP`, last section below), with a direct reflection proof for the ordered KS weights and a separate abstract comparison theorem with named hypotheses; the consistency theorem for the working-Gaussian reference (`thm:power`) keeps the Lean counterparts listed below, and its root-CvM variant and Corollary `cor:joint-main` are formalised in the same extension. The oracle orthogonality result now appears only in the supplement.


The first sections below concern the immutable `source-baseline.tex`,
not every new statement in the current supplement. Current submission
additions are recorded in the coverage table below and in the later sections.
A successful name/axiom audit alone does not establish statement equivalence.


## Current manuscript (27 November 2026): statement → Lean theorem

For every numbered statement of the paper and of the supplement, the Lean theorem (or the theorems,
one per part) that states the printed conclusion under the printed hypotheses. These theorems are in
the extension `exactpower/` (modules `EPExact*`, `EPRate*`, `EPActual`, `EPHomogeneous`) and in the
base library; they are proved from the base theorems listed in the later sections, which were the
steps of the written proofs. Numbers are those of the compiled documents.

| Statement | Label | Lean theorem(s) |
| --- | --- | --- |
| Lemma 1 (residual-space identities) | `lem:residual-space` | `ResidualProcesses.GLSProjections.combined_covariance`, `ResidualProcesses.GLSProjections.inverse_fixes_combined`, `ResidualProcesses.DiagnosticDecomposition.sqrt_fixes_combined`, `ResidualProcesses.DiagnosticDecomposition.whitening_fixes_combined`, `ResidualProcesses.GLSProjections.estimator_annihilates_combined`, `ResidualProcesses.GLSProjections.residual_fixes_combined`, `ResidualProcesses.GLSProjections.predictor_annihilates_combined`, `ResidualProcesses.GeneralProjection.residual_matrix_annihilates`, `ResidualProcesses.ProjectedLikelihood.residual_quadratic_decomposition`, `ResidualProcesses.LikelihoodSummaries.profiled_quadratic_summary`, `ResidualProcesses.LikelihoodSummaries.ml_objective_summary`, `ResidualProcesses.LikelihoodSummaries.reml_objective_summary` |
| Proposition 2 (exact conditional law of the primary processes) | `prop:exact-main` | `EP.ExactLaw.exact_main_prop`, `EP.ExactLaw.exact_main_prop_fit`, `EP.ExactLaw.symmetric_root_admissible` |
| Proposition 3 (symmetric calibration over scales) | `prop:finite-rank-main` | `ResidualProcesses.WeakRankCalibration.minp_exchangeable`; the numerical example after it: `EP.minp_example_B999` |
| Theorem 4 (exact conditional calibration) | `thm:exact-main` | `EP.ExactInstances.exact_main_single`, `EP.ExactInstances.exact_main_minp` |
| Corollary 5 (joint calibration across processes and scales) | `cor:joint-main` | `EP.ExactInstances.joint_main` |
| Corollary 6 (exact validity inside the fitted span) | `cor:blind-main` | `EP.ExactInstances.blind_main`, `EP.ExactInstances.blind_main_single` |
| Proposition 7 (mean function of the whitened process) | `prop:mean-main` | `EP.ExactMean.prop_mean_main` |
| Theorem 8 (power of the exact tests) | `thm:consistency-main` | bound: `EP.RateML.power_whole_line_ml`, `EP.RateML.power_grid_ml`, `EP.RateML.power_bound_rms_ml`; consistency: `EP.RateJoint.ks_joint`, `EP.RateJoint.grid_joint`, `EP.RateJoint.rms_joint`; minimum-`p` rule: `EP.RateML.power_bound_minp_ml`, `EP.RateColumns.minp_ks_joint`, `EP.RateColumns.minp_grid_joint`, `EP.RateColumns.minp_rms_joint` |
| Proposition S1 (the primary fixed-part process) | `prop:exact-F` | `EP.ExactLaw.exact_main_prop`, `EP.ExactSecondary.exact_F_secondary` |
| Lemma S2 (exact indicator statistics with ties) | `lem:implemented-indicator` | `ResidualProcesses.TiedIndicatorStatistics.ks_eq_sorted_prefix_max`, `ResidualProcesses.TiedIndicatorStatistics.ks_eq_projected_path_norm` |
| Lemma S3 (mean square of the secondary statistics under rotations) | `lem:exact-secondary-moment` | `EP.RateMoment.exact_secondary_moment`, `EP.RateMoment.exact_secondary_moment_indicator`, `EP.RateMoment.exact_secondary_moment_smooth` |
| Theorem S4 (power bound for the exact tests) | `thm:exact-power` | (i): `EP.RatePower.power_i_ks`, `EP.RatePower.power_i_grid`, `EP.RatePower.power_i_rms`; (ii): `EP.RateML.power_whole_line_ml`, `EP.RateML.power_grid_ml`, `EP.RateML.power_bound_rms_ml`; (iii): `EP.RatePower.power_iii_ks`, `EP.RatePower.power_iii_grid`, `EP.RatePower.power_iii_rms`, `EP.RateML.power_bound_minp_ml` |
| Theorem S5 (consistency for Gaussian draws) | `thm:power` | whole-line KS: `EP.RateGaussian.power_projected_indicator`, `EP.RateGaussian.power_projected_smooth`, `EP.RateGaussian.power_whitened_indicator`, `EP.RateGaussian.power_whitened_smooth`; grid statistic at a finite scale under (P1-G): `EP.RateGaussian.power_grid_projected_smooth`, `EP.RateGaussian.power_grid_whitened_smooth`; grid statistic with indicator weights: `EP.RateGaussian.power_grid_projected_indicator`, `EP.RateGaussian.power_grid_whitened_indicator`; (P0) in its printed form: `EP.RateGaussian.p0_indicator`, `EP.RateGaussian.p0_smooth`; root-CvM variant: `EP.rootCvm_consistency`, `EP.rootCvm_mc_rejects` |
| Corollary S6 (consistency of the exact tests) | `cor:exact-consistency` | (a): `EP.RateJoint.ks_consistency_joint`, `EP.RateJoint.grid_consistency_joint`; (b): `EP.RateJoint.rms_consistency_joint`; (c): `EP.RateJoint.ks_offset_joint`, `EP.RateJoint.grid_offset_joint`, `EP.RateJoint.rms_offset_joint`; the displayed bound: the six theorems `EP.RateJoint.ks_consistency_joint_bound` to `EP.RateJoint.rms_offset_joint_bound`; ML and REML fits: `EP.RateML.ks_consistency_ml`, `EP.RateML.grid_consistency_ml`, `EP.RateML.rms_consistency_ml` |
| Proposition S7 (mean functions under Gaussian alternatives) | `prop:mean-function` | formula: `ResidualProcesses.MeanFunction.mean_function_indicator`, `ResidualProcesses.MeanFunction.mean_function_quintic`, `EP.ExactMean.mean_function_quintic_kappa`, `EP.ExactMean.kappa_nonneg`, `EP.ExactMean.markCovariance_eq_zero_of_condVariance_eq_zero`; (a): `EP.ExactMean.part_a`, `EP.ExactMean.part_a_iff`; (b): `EP.ExactMean.part_b`, `EP.ExactMean.part_b_F`; (c): `ResidualProcesses.MeanFunction.projected_covariance_sum_zero`, `ResidualProcesses.MeanFunction.homogeneous_covariance_mean_zero`, `EP.Homogeneous.quintic`; (d): `ResidualProcesses.MeanFunction.random_effect_span_bias_zero`, `EP.Homogeneous.bias_iff` |
| Lemma S8 (quantile covering bound) | `lem:covering` | `ResidualProcesses.CDFGeometry.quantile_covering_bound` |
| Lemma S9 (a finite-pattern Gaussian modulus) | `lem:dyadic-modulus` | `ResidualProcesses.GaussianChaining.finite_gaussian_modulus`, `ResidualProcesses.GaussianChaining.finite_pattern_gaussian_modulus` |
| Lemma S10 (supremum of an anchored sub-Gaussian process) | `lem:anchored-supremum` | `EP.ExactAnchored.tail` |

## Current submission coverage

**Restructured paper (16 October 2026, branch `restructure-R`).** The paper's `O`-type marks are now
`R y` with `R = I − [X, Z][X, Z]⁺`, and the exact test is the main result; entry 55 of
`STATEMENT_CHANGES.md` records how every statement of the restructured paper and supplement is an
instance of the formal statements below (design `[Z, X]` with a zero-variance block, or the exact
calibration theorem with the mark map `R`), which statements were dropped, and the import closure
of the modules still needed (`pruning/`).

## Restructured paper and supplement (16 October 2026): statement → Lean

The marks of the `O`-type processes are `R y`, `R = I − [X, Z][X, Z]⁺`; every formal statement
about projected processes is stated for an arbitrary design matrix `G` with `residualMatrix G`
(`GeneralProjection`), so the `R` versions are the instances `G = [Z, X]` with a zero-variance
block (`STATEMENT_CHANGES.md`, entry 55). The project contains the transitive import closure of
the modules below and nothing else (`pruning/`).

| Statement | Label | Lean theorem(s) |
| --- | --- | --- |
| Proposition 3 (symmetric calibration over scales) | `prop:finite-rank-main` | `ResidualProcesses.DataDrivenRanks.exchangeable_rank_bounds`, `ResidualProcesses.DataDrivenRanks.card_lowRanks_le`, `ResidualProcesses.DataDrivenRanks.card_lowRanks_ge`; the numerical example after it (B = 999, five scales): `EP.minp_example_B999` (extension exactpower) |
| Supplement: exact orthogonality and modulus (`R` marks) | `lem:orthogonality`, `lem:modulus` | `ResidualProcesses.LMMOracle.residual_ordering_independent`, `ResidualProcesses.LMMOracle.residual_standard_normal_law`, `ResidualProcesses.GLSProjections.corrected_residual_law`, `ResidualProcesses.GLSProjections.corrected_residual_fitted_joint_independent`, `ResidualProcesses.LMMFiniteLaws.weighted_normal_kernel_model`, `ResidualProcesses.GeneralProjection.residual_relative_covariance` |
| Theorem 9 (asymptotic theory) (i) | `thm:asymptotic-main`, `thm:oracle`, `prop:O3-sufficient`, `cor:FO` | `ResidualProcesses.PrecompactFunctionalLimits.exists_precompact_functional_limit`, `ResidualProcesses.MixedFunctionalLimits.exists_mixed_functional_limit` and the module rows of Sections 3.1–3.2 below |
| Theorem 9 (ii) | `thm:estimated` | `ResidualProcesses.EstimatedProcesses.estimated_of_oracle_limit`, `ResidualProcesses.EstimatedProcesses.estimated_projected_indicator`, `ResidualProcesses.EstimatedProcesses.estimated_whitened_indicator` |
| Theorem 9 (iii) | `thm:secondary` | `ResidualProcesses.SecondaryTransfer.conditional_secondary_limit` |
| Theorem 9 (iv) | `prop:pvalues`, `prop:implemented-pvalues`, `lem:implemented-indicator`, `lem:sampled-ks` | `ResidualProcesses.MonteCarlo.mc_rejection_limit` and the `PValues`, `ImplementedCvM` rows below |
| Proposition S-minp-scales (joint calibration over scales) | `prop:minp-scales` | `ResidualProcesses.JointScaleCorollary.minp_fixed_of_joint_limits`, `ResidualProcesses.JointScaleCorollary.minp_growing_of_joint_limits`, `ResidualProcesses.WeakRankCalibration.minp_fixed`, `ResidualProcesses.WeakRankCalibration.minp_atomless`, `ResidualProcesses.ScaleConvolution.C_eq` (the convolution identity, with the `ScaleConvolution` module) |
| Proposition S-ml-F (estimation conditions for `F` from ML/REML rates) | `prop:ml-F` | `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_V123`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitening_expansion`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_smooth`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_indicator`, `ResidualProcesses.CovarianceReplacement.covariance_replacement_smooth`, `ResidualProcesses.CovarianceReplacement.covariance_replacement_indicator`, `ResidualProcesses.OrderingReplacementAffine.ordering_replacement_indicator_affine` |
| Proposition 6 (mean functions) | `prop:mean-main`, `prop:mean-function` | `ResidualProcesses.MeanFunction.fixed_effect_mean_function`, `ResidualProcesses.MeanFunction.fixed_effect_vanishes_iff` and the `MeanFunction` rows below |
| Theorem 8 (power of the exact tests) | `thm:consistency-main`, `lem:exact-secondary-moment`, `thm:exact-power`, `cor:exact-consistency` | Exact-power extension: `EP.OrderedKS.power_whole_line`, `EP.OrderedKS.power_grid`, `EP.OrderedKS.whole_line`, `EP.OrderedKS.grid_moment` (KS constant 2), `EP.power_bound_rms`, `EP.projected_moment`, `EP.profiled_variance_ge`; consistency for the actual rotations along a sequence of samples: `EP.Actual.ks_rate`, `EP.Actual.grid_rate`, `EP.Actual.rms_rate`, `EP.Actual.minp_rate_ks` (the rate sentences), `EP.Actual.ks_consistency`, `EP.Actual.grid_consistency`, `EP.Actual.rms_consistency`, `EP.Actual.ks_offset_consistency`, `EP.Actual.rms_offset_consistency` (Corollary S6 (a)–(c)) |
| Theorem S-power (consistency for the working-Gaussian reference) | `thm:power` | `ResidualProcesses.Consistency.consistency_projected_indicator`, `ResidualProcesses.Consistency.consistency_projected_smooth`, `ResidualProcesses.FittedGridConsistency.grid_consistency_projected_smooth`, `ResidualProcesses.FittedGridConsistency.grid_consistency_whitened_smooth`; root-CvM variant: `EP.rootCvm_consistency`, `EP.rootCvm_mc_rejects` (extension exactpower) |
| Theorem S-omitted-crossed-power (moved to the supplement of the fixed-mean paper on 23 November 2026; no longer a statement of this manuscript) | `thm:omitted-crossed-power` | `ResidualProcesses.ScalarFOCPower.consistency_fixed`, `ResidualProcesses.ScalarFOCPower.consistency_growing`, `ResidualProcesses.ScalarFOCPower.binomial_formula`, `ResidualProcesses.ScalarFOCFit.estimator_limits`, `ResidualProcesses.ScalarFOCSampling.block_law` |
| Lemma 1 (residual-space identities) | `lem:residual-space` | `ResidualProcesses.GLSProjections.combined_covariance`, `ResidualProcesses.GLSProjections.inverse_fixes_combined`, `ResidualProcesses.DiagnosticDecomposition.sqrt_fixes_combined`, `ResidualProcesses.DiagnosticDecomposition.whitening_fixes_combined`, `ResidualProcesses.GLSProjections.estimator_annihilates_combined`, `ResidualProcesses.GLSProjections.residual_fixes_combined`, `ResidualProcesses.GLSProjections.predictor_annihilates_combined`, `ResidualProcesses.GeneralProjection.residual_matrix_annihilates`, `ResidualProcesses.LikelihoodSummaries.profiled_quadratic_summary`, `ResidualProcesses.LikelihoodSummaries.ml_objective_summary`, `ResidualProcesses.LikelihoodSummaries.reml_objective_summary` |
| Proposition 2 (exact conditional law; `O`-type marks `R y`, `F` offset) | `prop:exact-main` | `ResidualProcesses.ConditionalDiagnosticAssembly.general_conditional_representation`, `ResidualProcesses.ConditionalDiagnosticAssembly.contained_O_marks`, `ResidualProcesses.ConditionalDiagnosticAssembly.contained_O_secondary`, `ResidualProcesses.GLSConditionalLaw.actual_gls_residual_identity` |
| Proposition S-exact-F (the fitted fixed-part process) | `prop:exact-F` | `ResidualProcesses.ConditionalDiagnosticAssembly.general_conditional_representation`, `ResidualProcesses.GLSConditionalLaw.corrected_joint_law`, `ResidualProcesses.GLSConditionalLaw.corrected_conditional_kernel`, `ResidualProcesses.SecondaryDiagnosticLaw.orthogonal_noise_independent`, `ResidualProcesses.SecondaryDiagnosticLaw.independent_subspace_replacement`, `ResidualProcesses.SecondaryDiagnosticLaw.extra_annihilates_noise`, `ResidualProcesses.SecondaryDiagnosticLaw.extra_uses_structured`, `ResidualProcesses.GeneralWhitenerGram.whitener_transpose_fixes`, `ResidualProcesses.GeneralWhitenerGram.general_whitener_secondary` (any whitener with `A V̂ Aᵀ = I` and `A R = R`: `Aᵀ R = R`, `J_F R = R J_F = R`, `J_F J_Fᵀ = I − A X I_X⁻¹ Xᵀ Aᵀ` symmetric idempotent, `E_F E_Fᵀ = Σ_F − R` positive semidefinite and `⪯ I − R`) |
| Theorem 4 (exact conditional calibration) | `thm:exact-main` | `ResidualProcesses.ExactConditionalCalibration.exact_conditional_calibration_general`, `ResidualProcesses.ExactConditionalCalibrationFO.exact_conditional_calibration_fitted`, `ResidualProcesses.ExactConditionalCalibrationSingle.exact_conditional_calibration_single`; minimum-`p` lower bound: `ResidualProcesses.ExactConditionalCalibrationSingle.minp_pvalue_interval` (reference law), `EP.joint_lower_bound`, `EP.joint_lower_unconditional` (extension exactpower, with the columns of one process) |
| Corollary 5 (joint calibration across processes and scales) | `cor:joint-main` | `EP.joint_calibration` (extension exactpower; an instance of `ResidualProcesses.ExactConditionalCalibration.exact_conditional_calibration_general`); lower bound under the no-ties condition: `EP.joint_lower_bound`, `EP.joint_lower_unconditional` (from `ResidualProcesses.WeakRankCalibration.minp_exchangeable`) |
| Corollary 6 (exact validity inside the fitted span) | `cor:blind-main` | `ResidualProcesses.ExactConditionalCalibration.exact_conditional_calibration_general` (arbitrary law of `b`; the random design `[Z, X]` for `v ∈ col[X, Z]`), `ResidualProcesses.InternalBlindness.internal_O_blindness` |
| Lemma S-projected-noise | `lem:projected-noise` | `ResidualProcesses.MLPrediction.ml_noise_and_prediction_asymptotic`, `ResidualProcesses.REMLPrediction.reml_noise_and_prediction_asymptotic` |
| Lemma S-projected-anticoncentration | `lem:projected-anticoncentration` | `ResidualProcesses.GaussianProjectedAntiConcentration.uniform_projected_cvm`, `ResidualProcesses.GaussianProjectedAntiConcentration.uniform_observed_cvm`, `ResidualProcesses.GaussianUniformCvM.uniform_cvm_anticoncentration`, `ResidualProcesses.GaussianUniformKS.uniform_ks_anticoncentration` |
| Lemma S-radial-conditioning | `lem:radial-conditioning` | RadialGeneral.radial_conditioning (companion paper), RadialGeneral.radial_conditioning_bl (companion paper) |
| Proposition S-gaussian-O (the Gaussian construction for the `O`-type processes) | `prop:gaussian-O` | `ResidualProcesses.DimensionRadialCalibration.contained_O_calibration_consistent`, `ResidualProcesses.DimensionRadialCalibration.general_scale_calibration_dim`, `ResidualProcesses.DimensionRadialCalibration.conditional_radial_replacement_dim` (with the design `[Z, X]`) |
| Remark after Proposition 7 (`P ê` = `R y` + a fixed component) | — | `ResidualProcesses.GLSCovariance.basic_projected_gls_cross_covariance`, `ResidualProcesses.TextFacts.cross_covariance_eq_zero_of_QX`, `ResidualProcesses.GLSProjections.alternative_projection_identity` |
| Auxiliary lemmas S6 | `lem:covering`, `lem:dyadic-modulus`, `lem:finite-gaussian-limit`, `lem:constructed-functional`, `lem:localized-geometries`, `lem:tight-finite-approximation`, `lem:anchored-supremum`, `lem:marked-supremum` | the rows of the appendix section below |


## Graph calibration integrated on 20 October 2026

| Statement | Label | Formal counterpart and audit |
| --- | --- | --- |
| Frozen-weight covariance identity | `prop:fg-identity` | `GraphCovariance.graph_process_unbiased_factored`, `GraphCovariance.gls_annihilates`; independent graph audit below |
| Finite-grid validity of F_G | `thm:fg-validity` | `FG.cvm_valid`; moment, fit-envelope, covariance-repair and radial-limit modules |
| ML/REML sufficient conditions for F_G | `cor:fg-ml-reml` | `FG.ml_reml_cvm_valid`, `FG.mlREMLLikelihoodControl`, `FG.joint_objective_minimum`, `FG.jointLikelihoodControl`, `FG.primaryCoefficientTaylor`, `FG.covarianceCoefficientTaylor`; actual likelihood/score identities and curvature-to-radius bound in the six `FGMLREML*` modules, audited separately |
| Design-determined working covariance | `cor:fg-fixed` | `FG.fixed_working_cvm_valid`, `FG.momentControl`, `FG.linearEstimatorControl`, `FG.linear_estimator_energy_mean`; fixed working covariance removes likelihood hypotheses while coefficient Taylor stability remains explicit |
| Bounded-degree nested and crossed designs | `thm:fg-bounded-degree` | `FG.design_cvm_valid`, `FG.design_fitted_cvm_valid`; `FG.reconstruction_energy`, `FG.reconstruction_mass`, `FG.schur_energy_bound`, `FG.supported_covariance_frob`, `FG.loading_score_energy`, `FG.observationCoefficientTaylor`, `FG.augmented_likelihood_fit_envelope`, `FG.likelihood_standard_rates`; coefficient-bound interpretation below |
| Dense crossing with strong working random effects | `thm:fg-dense-strong` | `FG.design_cvm_valid`, `FG.design_fitted_cvm_valid`, `FG.graph_minimum_feasible`, `FG.dense_comparison_energy`, `FG.near_identity_comparison`, `FG.residual_normal_entry_bound`, `FG.projection_trial_entry_bound`, `FG.projected_comparison_entry`, `FG.dense_correction_rate`, `FG.scoreEquationControl`; conditional design balances and fitting regularity remain hypotheses |


These modules are in `extensions/graph_calibration`, built against this
project by `make lean-graph`. The base audit checks label coverage; the
separate graph audit checks those declarations and their dependencies.
See that folder's `PROOF_MAP.txt` for the input conditions and the written
operator-norm reductions that are not complete formal derivations.
The ML/REML addition derives parameter-neighbourhood probabilities and
fitted-process envelopes from likelihood optimality, score moments and
coefficient Taylor bounds. It includes GLS mean estimation and the actual
ML and REML objectives. Localization/curvature and coefficient stability
remain explicit hypotheses; no general covariance-parameter consistency
theorem for arbitrary nested/crossed ML/REML fits is claimed.

The 22 October design additions are assembled from deterministic bounds, rather
than from an assumed covariance-estimator limit. `DesignAlgorithm` contains the
implemented repair and reference but no CLT, covariance-consistency or fitting
premise; `DesignRateBounds` supplies finite group moments and inverse-information
coefficient bounds. `designOracle` derives the CLT and quadratic concentration
inputs, and the two final assemblies invoke the existing complete rank theorem.
The written matrix-envelope hypotheses are interpreted in coefficient coordinates:
`pair_inverse_energy`, `reconstruction_energy` and the entry-mass inequalities give
the required energies and Taylor envelopes; scalar second derivatives and augmented
quantile localization are checked separately. The selection of smooth covariance
parameterizations, their uniform absolute envelopes and likelihood localization
remain explicit regularity conditions, not automatically verified model formulas.
For dense strong covariance, `graph_minimum_feasible` uses the literal masked
normal equations and mean constraints; `dense_comparison_energy` transfers its
bound under covariance domination. The stable comparison is an auxiliary proof
matrix and adds no projection to the implemented test. The two strong-crossed
assumptions—design balance and covariance domination—are not implied merely by
having many row and column levels. The bounded-working route has a different
scope and may cover omitted columns outside the working random-effect span.

**Historical record.** The table below summarizes the position of 11 October 2026 (the
previous structure of the paper); the table above is the current one. Later chronological
notes record intermediate states and must not be read as current completion claims. Every numbered theorem, lemma, proposition and corollary of the
current main paper and supplement has a Lean counterpart. Differences of
hypotheses, conclusions or proof route are listed in `STATEMENT_CHANGES.md`
(entries 24–47 for the results below); module-level lists of theorem names are in
the section "Theory completion (10 October 2026)" at the end of this file and in
the earlier chronological sections.

| Retained claim | Current formal scope |
| --- | --- |
| Source theory (Sections S1–S5 and Appendix B of the supplement; main Theorems 2–5, Propositions 2–3, Lemma 1) | Formalised as listed in the sections below for `source-baseline.tex`; the literature-based items in "Not formalized" remain cited. |
| `prop:ml-reml` (general multi-level case) and main `thm:ml-main` | `MLREMLGeneral*`: the replacement conditions (V1)–(V3), (V1′)–(V2′) and the whitening expansion from root-`n` rates, with (E3)/(E4) and the main-theorem expansion and limit; the rates remain hypotheses (entry 43). |
| `lem:weighted-clt`, `thm:non-gaussian-F` (non-Gaussian observation errors) | `NonGaussianCLT*` (weighted and multivariate CLT, Slutsky for triangular laws, energy LLN); `NonGaussianScalarF*` (nested design, (OC) null and crossed additive intercepts from the error law with ML/REML; general cell-constant effects given noise consistency; entry 44). |
| `thm:non-gaussian-F-general` (F processes in general designs under non-Gaussian errors) | Oracle limit `NonGaussianOracle*` (fourth-moment chaining, multivariate CLT, mixed-model form); replacement and joint limit `NonGaussianReplacement*`, `NonGaussianOrdering*` (Bernstein tails for indicators); end-to-end estimated F process `NonGaussianFComplete*` (indicator weights in the mixed model with exponential moments and (D_{1/2}); smooth weights with fourth moments); part (c) by composition with the secondary and p-value theorems (entry 45). |
| `thm:non-gaussian-projected`, `rem:projected-skew` (projected O and O_l indicator processes under non-Gaussian errors) | Oracle limit `NonGaussianProjectedOracle*` (nested random intercepts, conditioning on within-group multisets by block-permutation averaging, permutation moments, product characteristic-function CLT, level-summed chaining; Gaussian-mixture limit with marks Rε/σ, (O3) for ordering-cdf increments); fitted process `NonGaussianProjectedFit*` (Hoeffding for sampling without replacement, union bound over affine indicator patterns, energy-dependent invariant reference fit, ML/REML noise consistency under fourth moments); fixed-B KS and CvM calibration `NonGaussianProjectedFitMonteCarlo`; end to end `NonGaussianProjectedComplete`; the remark is a written computation (entry 46). |
| `thm:exact-main` (Statistical Papers version: exact conditional calibration for arbitrary fixed designs) | `ExactConditionalCalibration*`: conditional iid reference rows from the fitted summaries, conservative single-column and minimum-p ranks for every design, random-effect law and `B`; F with any whitener `W R = R`; zero-offset reduction under containment/orthogonal split (entry 47). |
| `prop:finite-rank-main`, `cor:data-driven-minp` (= main `cor:scale-main`), `lem:relative-scale`, eq. `scale-convolution` | `DataDrivenRanks`; parts (b)–(c) `WeakRankCalibration`; part (a) and the statistic level `JointScale*` (joint process limits from per-scale limits and joint (E2)/(S3); the joint limit is a stipulated candidate as in (E2), entry 39); `ScaleConvolution*` for the relative-scale lemma (scale-integral proof, entry 36), including the O_S and F secondary assertions. |
| `thm:nested-smooth`, `prop:projection-extensions`, `prop:quadratic-alternative`, `prop:finite-grid-extension` | `NestedSmooth*` (calibration with derived (PN), finite-dimensional and functional limits, positive limit variances); `ProjectionExtensions`; `QuadraticAlternative*`; `WeakRankFiniteGrid`. |
| `lem:radial-conditioning`, `lem:crossed-fit`, `thm:dense-crossed`, `cor:crossed-F`, `cor:crossed-quadratic-power` | `RadialGeneral*`; `DenseCrossed*` (fits, existence, consistency, calibration with derived (PN), F ≡ 0, joint process limits for fixed, indicator and relative scales, continuous nondegenerate statistic limit laws); `ScalarFCrossed*`, `ScalarFQuadratic`. |
| `lem:projected-noise`, `lem:likelihood-prediction`, `prop:projected-sufficiency`, `lem:projected-anticoncentration`, `thm:projected-calibration` (main Theorem 8), `cor:projected-layouts`, `prop:projected-sphere` | Complete actual ML/contrast-REML assemblies (`MLPrediction`, `REMLPrediction`); conditional mark kernels; uniform KS/root-CvM anti-concentration; `ContainedCalibration.contained_O_calibration` (explicit (PN)) and `projected_layouts`; the second form of main Theorem 8, with (R) and (T) replaced by noise-variance consistency and `r → ∞` for any summary-measurable fit, `DimensionRadialCalibration.contained_O_calibration_consistent` and `orthogonal_O_calibration_consistent` (entry 49); `SphericalCalibration`. |
| `prop:general-conditional`, `prop:conditional-size-bound`, `thm:general-grid-calibration`, `cor:orthogonal-fixed`, `prop:partial-gls`, `cor:within-dominance`, `lem:bounded-grid-radial`, `cor:balanced-random-coefficients` (= main `cor:profile-main`) | `ConditionalDiagnosticAssembly`; `ConditionalSizeBound`; `MLREMLGeneralCalibration` under explicit (GC)/(PN); the (GC) sufficient conditions are derived in `OrthogonalFixedCalibration`, `PartialGLS*`, `WithinDominance*`, `BoundedGrid*` and `BalancedProfile*`. |
| `lem:relative-root-stability`, `lem:uniform-F-replacement`, `thm:covariance-rate-F`, `lem:fixed-rank-nondegeneracy`, `cor:continuous-prediction-F` | `RootStability*`; `GaussianDudley*`, `WeightCovering`, `UniformReplacement` (tail form, entry 25); `OracleRankTransfer*`; `CovarianceRateF*`; `FixedRankGrid*`. |
| `thm:relative-boundary-F`, `cor:balanced-boundary-F`, `lem:cell-grid-nondegeneracy`, `cor:unbalanced-intercept-O` | `CovarianceRateF.relative_boundary_calibration`; `BalancedCrossedConsistency`, `BalancedOneLevelConsistency` and the direct route `BoundaryF*` (entry 26); `ObservedGridNondegeneracy`; `MLREMLInterceptFullCalibration`. |
| `cor:random-slope-grid`, `lem:component-prediction`, `cor:level-grid` | Full-ordering ML/REML assemblies under (SA); `ComponentRecovery`, `MLREMLComponentPrediction` and the three (DS) sufficient conditions; partial-ordering assemblies under (DS)/(LS), with Gaussian sufficient cases. |
| `lem:working-noise`, `cor:internal-blindness`, `cor:nested-blindness`, `thm:omitted-crossed-power` | `WorkingNoiseConsistency`; `InternalBlindness`, `NestedBlindness*`; `ScalarFNested`, `ScalarFOC*`; the Cholesky variant `F_C` in `CholeskyWhitening*` (entry 40). |
| `lem:omitted-slope-fit`, `thm:omitted-slope-diagnostics` | `OmittedSlope*` estimator, conditional-law and F assemblies; O-type local coupling, null calibration, conservative bounds and consistency in `OmittedSlopeO*` (direct E-grid lower bound, entry 28). |

Every numbered theorem, lemma, proposition and corollary of `source-baseline.tex`
is listed below with the Lean theorems that state and prove it. All Lean
names are fully qualified. `python3 audit.py` (run by
`./check.sh`) checks mechanically that every name in backticks below is a
project theorem, that `#print axioms` for each of them reports only
`propext`, `Classical.choice` and `Quot.sound`, and that every theorem-like
label of `source-baseline.tex` appears in this file.

Notation of the current paper: the residual projection is `P_n` (formerly
`Q_n`), the concatenated random-effect design is `Z_n` (formerly `G_n`), the
fitted values are `y_n^a` (formerly `u_n^a`), the outcome vector is `y_n`
(formerly `Y_n`), the raw residual is `e_n` (formerly `r_n`), and the weight vector is `σ_λ(v, t)` with `λ ∈ (0, ∞]`,
`σ_∞ = 1{x ≤ 0}` (formerly `a_t(u)` for indicators and `s_{λ,t}(u)` for
smooth weights). The indicator and smooth cases share one set of conditions
(O1)–(O3), (E1)–(E4), (S0)–(S4); the Lean project keeps separate theorems
for the two cases, listed on separate lines below. Lean identifiers were not
renamed.

Status legend:

- **Proved**: every assertion of the paper statement has a Lean theorem with
  no placeholders and only the three standard axioms.
- Where a paper statement has several parts, each part is listed on its own
  line.
- Where the Lean statement differs from the paper's wording (for example a
  more general hypothesis, or a hypothesis made explicit), the difference is
  logged in `STATEMENT_CHANGES.md` under the entry number given in the
  "Changes" column.

## Section 3.1: oracle processes

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| `lem:orthogonality` | `e^F ∣ D ~ N(0,I)` | `ResidualProcesses.LMMWhitening.whitened_standard_normal_law`, `ResidualProcesses.RandomLMMKernels.original_random_conditional_kernel` | Proved | 1 |
| | `e^{O_S}` ⟂ `y^{O_S}` given `D`, `e^{O_S} ∣ D ~ N(0,P)` | `ResidualProcesses.LMMOracle.residual_ordering_independent`, `ResidualProcesses.LMMOracle.residual_standard_normal_law`, `ResidualProcesses.LMMConditionalLaw.oracle_joint_law`, `ResidualProcesses.LMMOriginalSpace.original_sample_conditional_kernel` | Proved | 1 |
| | `W_n` given `(y,D)` is centered Gaussian with kernel `K_n` | `ResidualProcesses.LMMFiniteLaws.weighted_normal_kernel_model` | Proved | 1 |
| `lem:modulus` | `Σ^F = I`, `Σ^{O_S} = P`, `‖Σ‖_op ≤ 1` | `ResidualProcesses.GeneralProjection.residual_relative_covariance`, `ResidualProcesses.LMMWhitening.standardized_whitening_covariance`, `ResidualProcesses.CorollaryFO.corollary_FO` | Proved | — |
| | `ρ_n²(s,t) ≤ F_n(t) − F_n(s)`, indicator weights | universal_indicator_modulus (companion paper), `ResidualProcesses.LMMIndicatorOracle.canonical_metric_domination` | Proved | — |
| | the same bound for smooth weights (finite `λ`) | `ResidualProcesses.SmoothMatrices.canonical_metric_domination` | Proved | — |
| `thm:oracle` | `O_S`, `λ = ∞`, (O3): limit, tightness, uniformly continuous paths | `ResidualProcesses.LMMGlobalOracle.original_global_indicator_limit` | Proved | 1, 2, 3, 4 |
| | `F`, `λ = ∞`, (O3) | `ResidualProcesses.LMMGlobalWhitened.original_global_whitened_indicator_limit` | Proved | 1, 2, 3, 4 |
| | `O_S`, `λ = ∞`, (O3-L) | `ResidualProcesses.LMMLocalizedOracle.original_localized_indicator_limit` | Proved | 1, 2, 3, 5 |
| | `F`, `λ = ∞`, (O3-L) | `ResidualProcesses.LMMLocalizedWhitened.original_localized_whitened_indicator_limit` | Proved | 1, 2, 3, 5 |
| | `O_S` / `F`, finite `λ`, (O3) | `ResidualProcesses.SmoothGlobalOracle.original_global_smooth_limit`, `ResidualProcesses.SmoothGlobalWhitened.original_global_whitened_smooth_limit` | Proved | 1, 2, 3, 4 |
| | `O_S` / `F`, finite `λ`, (O3-L) | `ResidualProcesses.SmoothLocalizedOracle.original_localized_smooth_limit`, `ResidualProcesses.SmoothLocalizedWhitened.original_localized_whitened_smooth_limit` | Proved | 1, 2, 3, 5 |
| | the quintic weight `σ_λ` satisfies the weight conditions | `ResidualProcesses.QuinticSmoothing.sigma_contDiff`, `ResidualProcesses.QuinticSmoothing.sigma_piecewise` (the weight itself is the definition `QuinticSmoothing.weight`) | Proved | — |
| | (O2)'s nonnegative-definiteness is implied by the convergence itself | `ResidualProcesses.CovarianceLimitPSD.weighted_limit_kernel_posSemidef`, `ResidualProcesses.CovarianceLimitPSD.gram_limit_kernel_posSemidef` | Proved (remark) | — |
| `cor:FO` | `K^F(s,t) = F^F(s∧t)`, `Σ^{O_S} = P`, whitening identity, moduli (no group-count condition) | `ResidualProcesses.CorollaryFO.corollary_FO` | Proved | — |

## Section 3.2: estimated parameters

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| `thm:estimated` | `O_S`, `λ = ∞`, (O3): expansion and limit `G − Aᵀ T` | `ResidualProcesses.EstimatedProcesses.estimated_projected_indicator` | Proved | 1, 2, 3, 4, 6, 8 |
| | `F`, `λ = ∞`, (O3) | `ResidualProcesses.EstimatedProcesses.estimated_whitened_indicator` | Proved | 1, 2, 3, 4, 6, 8 |
| | `O_S` / `F`, `λ = ∞`, (O3-L) | `ResidualProcesses.EstimatedProcesses.estimated_projected_indicator_localized`, `ResidualProcesses.EstimatedProcesses.estimated_whitened_indicator_localized` | Proved | 1, 2, 3, 5, 6, 8 |
| | the exact plug-in identity `Ŵ = W − A_nᵀ√n d + R_ord + R_cov` (eq. feasible-identity) | `ResidualProcesses.EstimatedProcesses.feasible_identity` | Proved | — |

## Section 3.3: secondary processes

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| `thm:secondary` | `O_S`, `λ = ∞` | `ResidualProcesses.SecondaryIndicator.secondary_projected_indicator` | Proved | 1, 2, 3, 4, 6, 9, 10, 11 |
| | `F`, `λ = ∞` | `ResidualProcesses.SecondaryIndicator.secondary_whitened_indicator` | Proved | 1, 2, 3, 4, 6, 9, 10, 11 |
| | `O_S` / `F`, finite `λ` | `ResidualProcesses.SecondarySmooth.secondary_projected_smooth`, `ResidualProcesses.SecondarySmooth.secondary_whitened_smooth` | Proved | 1, 2, 3, 4, 6, 9, 10, 11 |
| | abstract transfer used by all four | `ResidualProcesses.SecondaryTransfer.conditional_secondary_limit` | Proved | — |

## Section 3.4: test statistics and `p`-values

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| `prop:pvalues` | (i) `T_KS(Ŵ) ⇝ T_KS(Ĝ)`: continuous mapping for the supremum norm, primary process | `ResidualProcesses.PValues.ks_primary`, `ResidualProcesses.PValues.ks_primary_law` | Proved | 17 |
| | (i) the conditional law of `T_KS(Ŵ^#)` converges in bounded-Lipschitz distance | `ResidualProcesses.PValues.ks_conditional` | Proved | 17 |
| | (iii) a continuous cdf is uniformly continuous; bounded-Lipschitz closeness gives uniform cdf closeness | `ResidualProcesses.PValues.cdf_uniformly_continuous`, `ResidualProcesses.PValues.cdf_close_of_bl_close` | Proved | 17 |
| | (iii) `p_n = 1 − Φ(T(Ŵ)) + o_p(1)` | `ResidualProcesses.PValues.pvalue_expansion`, `ResidualProcesses.PValues.pvalue_expansion_in_probability` | Proved | 17 |
| | (iii) the probability integral transform for a continuous cdf | `ResidualProcesses.PValues.probability_integral_transform`, `ResidualProcesses.PValues.tail_probability_transform` | Proved | 17 |
| | (iii) `P(p_n ≤ α) → α`, in outer form (upper and lower probabilities) | `ResidualProcesses.PValues.pvalue_uniform` | Proved | 17 |
| | (ii) CvM for arbitrary fitted probability measures: upper-integral extension, equality with the ordinary integral on measurable paths, local Lipschitz continuity, compact approximation and limit transfer | `ResidualProcesses.MeasureCramerVonMises.measureCvm_eq_integral`, `ResidualProcesses.MeasureCramerVonMises.measureCvm_lipschitz`, `ResidualProcesses.MeasureCramerVonMises.measureCvm_continuous`, `ResidualProcesses.MeasureCramerVonMises.cvm_close_on_compact`, `ResidualProcesses.MeasureCramerVonMises.cvm_primary`, `ResidualProcesses.MeasureCramerVonMises.cvm_conditional` | Proved | 17 |
| | (ii) uniform fitted-cdf convergence supplies the exact good-event premise (oscillation ε/3, integration error ε); actual application to both primary and conditional CvM limits | `ResidualProcesses.CDFEquicontinuous.integral_close_of_cdf`, `ResidualProcesses.CDFEquicontinuous.integral_convergence_of_cdf`, `ResidualProcesses.CDFCvMLimits.measure_good_events`, `ResidualProcesses.CDFCvMLimits.empirical_good_events`, `ResidualProcesses.CDFCvMLimits.primary_from_cdf`, `ResidualProcesses.CDFCvMLimits.conditional_from_cdf` | Proved | 17 |
| | (ii) the actual smooth Stieltjes and empirical ordering measures, their cdfs, the empirical finite-average identity, and threshold measurability of the paper's finite-sample paths | `ResidualProcesses.CDFCvMLimits.smoothMeasure_cdf`, `ResidualProcesses.CDFCvMLimits.empiricalMeasure_cdf`, `ResidualProcesses.CDFCvMLimits.empirical_statistic_eq`, `ResidualProcesses.CDFCvMLimits.smooth_path_measurable`, `ResidualProcesses.CDFCvMLimits.indicator_path_measurable` | Proved | 17 |
| | (ii) complete CvM primary and conditional conclusions with the smooth or empirical measure substituted and its cdf premise discharged | `ResidualProcesses.CDFCvMLimits.smooth_primary_from_cdf`, `ResidualProcesses.CDFCvMLimits.smooth_conditional_from_cdf`, `ResidualProcesses.CDFCvMLimits.empirical_primary_from_cdf`, `ResidualProcesses.CDFCvMLimits.empirical_conditional_from_cdf` | Proved | 17 |
| | (iii) Monte Carlo: the count of exceedances is binomial under the product of the multiplier laws; `∫₀¹ P(Bin(B,u) < k) du = k/(B+1)` | `ResidualProcesses.MonteCarlo.binomial_count_law`, `ResidualProcesses.MonteCarlo.binomial_cdf_law`, `ResidualProcesses.MonteCarlo.integral_pow_mul_one_sub_pow`, `ResidualProcesses.MonteCarlo.binomial_cdf_integral` | Proved | 17 |
| | (iii) Monte Carlo: `P_#{p̂ ≤ α} = P(Bin(B, p_n) < ⌊α(B+1)⌋)` and `P(p̂_n ≤ α) → ⌊α(B+1)⌋/(B+1)` | `ResidualProcesses.MonteCarlo.mcPValue_le_iff`, `ResidualProcesses.MonteCarlo.mc_rejection_probability`, `ResidualProcesses.MonteCarlo.mc_pvalue_limit`, `ResidualProcesses.MonteCarlo.mc_rejection_limit` | Proved | 17 |

## Section 3.5: behaviour under alternatives

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| `thm:power` | the primary statistic exceeds `(c/2)√n` with probability → 1 under (P1)–(P3) | `ResidualProcesses.Consistency.primary_statistic_diverges` | Proved | 16 |
| | conditional tightness of the secondary statistic (`O_p` form) from the sup tail, (P0) and (S1); no null hypothesis | `ResidualProcesses.Consistency.secondary_statistic_tight`, `ResidualProcesses.Consistency.tight_transfer_off_bad` | Proved | 16 |
| | `p_n →_p 0` (abstract) | `ResidualProcesses.Consistency.pvalue_tendsto_zero`, `ResidualProcesses.Consistency.consistency_of_secondary` | Proved | 16 |
| | the Monte Carlo `p`-value rejects when `α(B+1) ≥ 1` | `ResidualProcesses.Consistency.mc_pvalue_rejects`, `ResidualProcesses.Consistency.mcPValue_le_of_none` | Proved | 16 |
| | the paper's secondary processes: `O_S` and `F`, indicator (`λ = ∞`) and smooth (finite `λ`) weights | `ResidualProcesses.Consistency.consistency_projected_indicator`, `ResidualProcesses.Consistency.consistency_whitened_indicator`, `ResidualProcesses.Consistency.consistency_projected_smooth`, `ResidualProcesses.Consistency.consistency_whitened_smooth` | Proved | 16 |
| | the implemented fitted-grid statistic `K_n` (maximum over the fitted values): bounded by the whole-line supremum; under (P1)–(P3) and (P1-G) it exceeds `(c/2)√n` with probability → 1, for a data-dependent grid and witness; if the grid attains the supremum (indicator weights, `lem:implemented-indicator`) (P1-G) is not needed | `ResidualProcesses.FittedGridConsistency.abs_gridValues_le_norm`, `ResidualProcesses.FittedGridConsistency.norm_gridValues_le`, `ResidualProcesses.FittedGridConsistency.grid_lower_bound`, `ResidualProcesses.FittedGridConsistency.primary_grid_statistic_diverges`, `ResidualProcesses.FittedGridConsistency.primary_grid_statistic_diverges_of_attained` | Proved | 53 |
| | conditional tightness of the reference grid statistic from that of the whole-line supremum; `p_n →_p 0` and the Monte Carlo `p`-value for the implemented statistic (abstract) | `ResidualProcesses.FittedGridConsistency.grid_tight_of_path_tight`, `ResidualProcesses.FittedGridConsistency.grid_pvalue_tendsto_zero`, `ResidualProcesses.FittedGridConsistency.grid_mc_pvalue_rejects`, `ResidualProcesses.FittedGridConsistency.grid_consistency_of_secondary` | Proved | 53 |
| | the paper's reference processes with the implemented statistic at a finite scale: `O_S` and `F`, smooth weights, under (S0), (P0), (S1), (P1)–(P3) and (P1-G) | `ResidualProcesses.FittedGridConsistency.grid_consistency_projected_smooth`, `ResidualProcesses.FittedGridConsistency.grid_consistency_whitened_smooth` | Proved | 53 |
| | the Lipschitz sufficient condition for (P1-G): `|Σ_i {σ(y_i − g) − σ(y_i − t)} e_i| ≤ L |g − t| Σ_i |e_i|` for an `L`-Lipschitz weight; the constant `15λ/8` of the quintic weight, the resulting sufficient condition and the transfer of (P1-G) along (P3) are in the extension exactpower (`EP.quintic_lipschitz`, `EP.p1g_of_quintic`, `EP.p1g_transfer`) | `ResidualProcesses.FittedGridConsistency.lipschitz_visibility` | Proved | 53 |
| `prop:mean-function` | Stein's identity for linear functionals of a standard normal vector, indicator and smooth weights | `ResidualProcesses.MeanFunction.stein_indicator`, `ResidualProcesses.MeanFunction.stein_smooth` | Proved | 15 |
| | the mean-function formula (eq. mean-function-formula), `λ = ∞` and smooth weights, and the quintic weight | `ResidualProcesses.MeanFunction.mean_function_indicator`, `ResidualProcesses.MeanFunction.mean_function_smooth`, `ResidualProcesses.MeanFunction.mean_function_quintic` | Proved | 15 |
| | (a) the `F` process: partial sums of the bias; vanishing iff `w = 0` for distinct fitted values; `w = 0` iff `μ = Xβ*` | `ResidualProcesses.MeanFunction.fixed_effect_mean_function`, `ResidualProcesses.MeanFunction.fixed_effect_mean_function_indicator`, `ResidualProcesses.MeanFunction.fixed_effect_vanishes_iff`, `ResidualProcesses.MeanFunction.bias_zero_iff` | Proved | 15 |
| | (b) under the null hypothesis `w = 0` and `γ_i = 0` | `ResidualProcesses.MeanFunction.null_bias_zero`, `ResidualProcesses.MeanFunction.null_covariance_zero` | Proved | 15 |
| | (c) `∑ γ_i = 0` for every `Ω`; homogeneous fitted values give `m ≡ 0` | `ResidualProcesses.MeanFunction.projected_covariance_sum_zero`, `ResidualProcesses.MeanFunction.homogeneous_covariance_mean_zero` | Proved | 15 |
| | (d) a mean shift inside `col(Z)` is invisible to `O_S` | `ResidualProcesses.MeanFunction.random_effect_span_bias_zero` | Proved | 15 |

## Section 4: verifying the conditions

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| `prop:O3-sufficient` | (a) dominated ordering limit, `λ = ∞`: (O1) + a.s. domination ⇒ (O3) | `ResidualProcesses.OrderingSubMeasurability.dominated_random_limit_sub` (also `ResidualProcesses.OrderingDomination.dominated_random_limit`, ambient measurability) | Proved | 7 |
| | (a) deterministic case, `λ = ∞`: (O1) with deterministic `F` ⇒ (O3) with `F0 = F`, `C = α = 1` | `ResidualProcesses.OrderingDomination.deterministic_ordering_limit` | Proved | — |
| | (a) for finite `λ`, `O_S` and `F` | `ResidualProcesses.SmoothInstances.smooth_ordering_condition_implies_global_projected`, `ResidualProcesses.SmoothInstances.smooth_ordering_condition_implies_global_whitened`, `ResidualProcesses.SmoothInstances.smooth_deterministic_ordering_limit_projected`, `ResidualProcesses.SmoothInstances.smooth_deterministic_ordering_limit_whitened`, `ResidualProcesses.SmoothInstances.smooth_dominated_random_limit_projected`, `ResidualProcesses.SmoothInstances.smooth_dominated_random_limit_whitened` | Proved | 7 |
| | (b) tight random environment ⇒ (O3-L), `λ = ∞` | `ResidualProcesses.OrderingSubMeasurability.compact_environment_localization_sub` | Proved | 7 |
| | (b) for finite `λ` | `ResidualProcesses.SmoothInstances.smooth_compact_environment_localization_projected`, `ResidualProcesses.SmoothInstances.smooth_compact_environment_localization_whitened` | Proved | 7 |
| | (c) continuous random limit ⇒ (O3-L), `λ = ∞` | `ResidualProcesses.OrderingSubMeasurability.continuous_random_limit_localization_sub` | Proved | 7 |
| | (c) for finite `λ` | `ResidualProcesses.SmoothInstances.smooth_continuous_random_limit_localization_projected`, `ResidualProcesses.SmoothInstances.smooth_continuous_random_limit_localization_whitened` | Proved | 7 |
| | (d) for finite `λ`, (O1) alone ⇒ (O3-L) | `ResidualProcesses.SmoothCDFRegularity.smooth_ordering_implies_localization` | Proved | — |
| | (e) uniform kernel route, `ζ = 4δ`, `λ = ∞` | `ResidualProcesses.OrderingSubMeasurability.uniform_kernel_ae_domination_sub` (also `ResidualProcesses.OrderingLocalization.uniform_kernel_ae_domination`) | Proved | 7 |
| | (e) for finite `λ` | `ResidualProcesses.SmoothInstances.smooth_uniform_kernel_ae_domination_projected`, `ResidualProcesses.SmoothInstances.smooth_uniform_kernel_ae_domination_whitened` | Proved | 7 |
| | (f) projection route: `ρ² = n⁻¹‖P(σ_t − σ_s)‖²`; the decomposition gives (O3) | `ResidualProcesses.ProjectionRemarks.canonical_metric_sq_eq`, `ResidualProcesses.ProjectionRemarks.canonical_metric_sq_le_remainder`, `ResidualProcesses.ProjectionRemarks.decomposition_global_domination` | Proved | — |
| | (O3) implies (O3-L) (text after (O3-L)) | `ResidualProcesses.OrderingSubMeasurability.global_implies_localized_sub` | Proved | — |
| `thm:ordering-smooth` | (E3) for finite `λ` under (V1)–(V3): Taylor expansion, bump decomposition of `σ_λ'`, weighted supremum tails, independence transfer | `ResidualProcesses.OrderingReplacementSmooth.ordering_replacement_smooth` | Proved | 19 |
| | the Taylor bound and the bump decomposition of the quintic derivative | `ResidualProcesses.QuinticBump.sigma_taylor`, `ResidualProcesses.QuinticBump.derivative_decomposition`, `ResidualProcesses.QuinticBump.bumpLow_monotone`, `ResidualProcesses.QuinticBump.bumpHigh_monotone` | Proved | — |
| | weighted smooth supremum tail (the anchored bound for marks `v_i (Γξ)_i`) and the independence transfer | `ResidualProcesses.WeightedSupremum.weighted_smooth_sup_tail`, `ResidualProcesses.OrderingReplacementSmooth.indep_tail_transfer`, `ResidualProcesses.OrderingReplacementSmooth.weighted_path_bounded` | Proved | — |
| `thm:ordering-indicator` | (E3) for `λ = ∞`, `F`, linear estimator `d = Λ e^F` under (D): projection split, finite-pattern chaining, integration over the row-space component | `ResidualProcesses.OrderingReplacementIndicator.ordering_replacement_indicator_linear`, `ResidualProcesses.OrderingReplacementIndicator.ordering_replacement_indicator_linear_real` | Proved | 19 |
| `thm:ordering-affine` | (E3) for `λ = ∞` and any process under the affine perturbation (V1′)–(V2′), (V3) and (D_{1/2−κ}): Gaussian union bound over the finite pattern set, band bound, rational reduction, independence transfer | `ResidualProcesses.OrderingReplacementAffine.ordering_replacement_indicator_affine`, `ResidualProcesses.OrderingReplacementAffine.ordering_replacement_indicator_affine_of_count` | Proved | 20 |
| | Step 1: at most `(2n+1)^{D+2}` pattern pairs (homogeneous halfspaces shatter no `m+1` points; Pajor's inequality and the Sauer–Shelah lemma from Mathlib) | `ResidualProcesses.HalfspacePatterns.not_shatters_of_card_gt`, `ResidualProcesses.HalfspacePatterns.vcDim_halfspaceFamily_le`, `ResidualProcesses.HalfspacePatterns.card_halfspaceFamily_le`, `ResidualProcesses.HalfspacePatterns.ncard_patternPairs_le` | Proved | — |
| `thm:covariance-replacement` | (a) `O_S`: scale consistency and a bounded fitted process at the true scale give (E4), indicator and smooth weights | `ResidualProcesses.CovarianceReplacement.scale_replacement_smooth`, `ResidualProcesses.CovarianceReplacement.scale_replacement_indicator` | Proved | 19 |
| | (a) the fitted process at the true scale is bounded from (E3), the bounded oracle process and (V3) | `ResidualProcesses.CovarianceReplacement.fitted_true_scale_bounded_smooth`, `ResidualProcesses.CovarianceReplacement.fitted_true_scale_bounded_indicator`, `ResidualProcesses.CovarianceReplacement.oracle_process_bounded_smooth`, `ResidualProcesses.CovarianceReplacement.oracle_process_bounded_indicator` | Proved | 19 |
| | (b) `F`: the whitening expansion gives (E4), with the conditions in the form that survives crossed designs (`‖M'_k V^{1/2}‖_op`, `n^{-1/2}‖M'_k X‖_op`, `‖R_n V^{1/2}‖_op`, `n^{-1/2}‖R_n X‖_op`), finite `λ` (Lipschitz weights) and `λ = ∞` under (D_{1/2}) | `ResidualProcesses.CovarianceReplacement.covariance_replacement_smooth`, `ResidualProcesses.CovarianceReplacement.covariance_replacement_indicator`, `ResidualProcesses.CovarianceReplacement.covariance_replacement_generic` | Proved | 19 |
| | contraction tails used in (b): indicator supremum, coordinate maximum, weighted absolute sums | `ResidualProcesses.WeightedSupremum.contraction_indicator_sup_tail`, `ResidualProcesses.WeightedSupremum.contraction_coordinate_max_tail`, `ResidualProcesses.WeightedSupremum.weighted_abs_sum_tail` | Proved | — |
| `prop:ml-reml` | random-intercept instance (eq. random-intercept-formulas): `V(c)⁻¹ = I − H(c)`, `H = C V⁻¹`, `V^{-1/2}` closed form, and the orthogonality `P V Hᵀ = P V (∂_c H)ᵀ = 0` behind (V2) | `ResidualProcesses.RandomInterceptInstance.V_inv`, `ResidualProcesses.RandomInterceptInstance.H_eq_C_mul_Vinv`, `ResidualProcesses.RandomInterceptInstance.W_mul_W`, `ResidualProcesses.RandomInterceptInstance.residual_mul_V_mul_H_transpose`, `ResidualProcesses.RandomInterceptInstance.residual_mul_V_mul_Hderiv_transpose` | Proved | 19 |
| | random-intercept instance: the perturbation identity (V1) with its remainder bound and the operator bounds of `H`, `∂_c H`, `I − H`, `V` | `ResidualProcesses.RandomInterceptInstance.fitted_perturbation`, `ResidualProcesses.RandomInterceptInstance.remainder_sq_le`, `ResidualProcesses.RandomInterceptInstance.H_mulVec_sq_le`, `ResidualProcesses.RandomInterceptInstance.Hderiv_mulVec_sq_le`, `ResidualProcesses.RandomInterceptInstance.one_sub_H_mulVec_sq_le`, `ResidualProcesses.RandomInterceptInstance.V_mulVec_sq_le` | Proved | 19 |
| | random-intercept instance: the scalar Taylor bounds `κ_g`, `a_g` and the whitening expansion (eq. whitening-expansion) with an explicit remainder constant | `ResidualProcesses.RandomInterceptInstance.abs_kappa_taylor_le`, `ResidualProcesses.RandomInterceptInstance.abs_aCoef_taylor_le`, `ResidualProcesses.RandomInterceptInstance.whitening_expansion` | Proved | 19 |
| | random-intercept instance, assembled: (E3) for the `O` process with smooth weights from root-`n` rates of `β̂` and `ĉ` (bounded group sizes, bounded covariates, `ĉ ≥ 0`), via `thm:ordering-smooth` | `ResidualProcesses.RandomInterceptVerification.random_intercept_ordering_replacement_smooth` | Proved | 19 |
| | random-intercept instance, assembled: (E4) for the `F` process with Lipschitz smooth weights from root-`n` rates of `β̂`, `σ̂`, `ĉ`, via `thm:covariance-replacement`(b) | `ResidualProcesses.RandomInterceptVerification.random_intercept_covariance_replacement_smooth` | Proved | 19 |
| | random-intercept instance, assembled: (E3) for the `O` process with indicator weights from root-`n` rates of `β̂` and `ĉ` and (D_{1/4}) for the oracle fitted values, via the exact affine representation (B) and `thm:ordering-affine` | `ResidualProcesses.RandomInterceptVerification.random_intercept_ordering_replacement_indicator` | Proved | 20 |
| | general multi-level case, part (a): matrix calculus of `θ ↦ H_S(θ)` and `V(θ)^{-1/2}`, (V1)–(V3) for every process, bounded `‖V‖`, the whitening expansion, and (E3)/(E4) for finite `λ`, for `F` under (D_{1/2}) and for `O_S` under (B) and (D_{1/4}) | `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_projected_V123`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_V123`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_covariance_bounded`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitening_expansion`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_projected_smooth`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_smooth`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_indicator`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_projected_indicator` | Proved | 43 |
| | general case, part (b): (V1)–(V3) and (V1′)–(V2′) for every `O_S` under (B), and the consequences | `ResidualProcesses.MLREMLGeneralProposition.ml_reml_b_projected_V123`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_b_projected_V1'V2'`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_b_projected_smooth`, `ResidualProcesses.MLREMLGeneralProposition.ml_reml_b_projected_indicator` | Proved | 43 |
| | the sufficiency of nested designs for (B), the shrinkage- and whitening-coefficient rates in balanced crossed layouts, the second-order expansion for unbalanced crossed designs, the Chernoff justification of (D_{1/4}), and the cited ML/REML rates | — | Not formalized (paper only; see `NOTES.md`) | — |
| `prop:thesis-projections` | `P₁` formulas, orthogonal projections | `ResidualProcesses.GeneralPenrose.augmented_gram_formula`, `ResidualProcesses.GeneralPenrose.residual_pseudoinverse_formula` | Proved | — |
| | `P₁R = P₂R = P₁` | `ResidualProcesses.GLSProjections.alternative_projection_identity`, `ResidualProcesses.GLSConditionalLaw.actual_gls_residual_identity` | Proved | — |
| | `e₁ ~ N(0,P₁)`, independent of `β̂` and all `ŷ` | `ResidualProcesses.GLSProjections.corrected_residual_law`, `ResidualProcesses.GLSProjections.corrected_residual_fitted_joint_independent`, `ResidualProcesses.GLSConditionalLaw.corrected_conditional_kernel`, `ResidualProcesses.RandomGLS.original_sample_conditional_kernel` | Proved | — |
| | the nonzero cross-covariance (eq. Q-GLS-covariance) and the three-observation counterexample; `P X = 0` makes it vanish | `ResidualProcesses.GLSCovariance.basic_projected_gls_cross_covariance`, `ResidualProcesses.GLSCovariance.three_observation_counterexample`, `ResidualProcesses.TextFacts.cross_covariance_eq_zero_of_QX` | Proved | — |
| `rem:projection-power` | group-constant fitted values give `W^O ≡ 0`; `P e = P ε`; `H_S P = 0` | `ResidualProcesses.ProjectionRemarks.group_constant_indicator_process_zero`, `ResidualProcesses.ProjectionRemarks.oracle_path_zero`, `ResidualProcesses.ProjectionRemarks.residual_shift`, `ResidualProcesses.ProjectionRemarks.predictor_residual_annihilates` | Proved | — |

## Section 5: the paired example

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| | consistency | `ResidualProcesses.ExampleLimits.fittedVariances_consistency` | Proved | — |
| `lem:paired-oracle` | (O1)–(O3) with the stated `F^O`, `K^O`, `ρ₀` and representation | `ResidualProcesses.PairedOracleConditions.paired_oracle_lemma` | Proved | — |
| | the individual conditions | `ResidualProcesses.PairedOracleConditions.oracle_cdf_small`, `ResidualProcesses.PairedOracleConditions.oracle_kernel_in_probability`, `ResidualProcesses.PairedOracleConditions.oracle_global_domination` | Proved | — |
| `lem:paired-sample-centering` | `‖U_m − V_m‖ → 0` | `ResidualProcesses.EmpiricalCentering.uniform_sample_centering` | Proved | — |
| | finite-dimensional limit `ℍ` | `ResidualProcesses.PairedFunctional.sample_finite_limit` | Proved | — |
| `lem:paired-functional` | `U_m ⇝ ℍ` | `ResidualProcesses.PairedFunctional.exists_sample_functional_limit` | Proved | — |
| `thm:paired-example` | (M1)–(M2) | `ResidualProcesses.PairedModel.paired_model_conditions` | Proved | 13 |
| | (O1)–(O3) | `ResidualProcesses.PairedOracleConditions.paired_oracle_lemma` | Proved | 13 |
| | (E3), (E4) | `ResidualProcesses.PairedRemainders.original_array_E3`, `ResidualProcesses.PairedRemainders.original_array_E4` | Proved | 13 |
| | (S2), (S4) | `ResidualProcesses.PairedSecondaryConditions.original_array_secondary_conditions` | Proved | 13 |
| | "all the assumptions of Theorem `thm:estimated` hold": the general theorem instantiated literally with the paired matrices, deterministic design, `Λ = D₁ I`, `σ = √(2w)` and the cdf-semimetric index |  | Proved | 13 |

## Appendix B: auxiliary lemmas

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| `lem:covering` | `N(ε) ≤ 1 + (C/ε²)^{1/α}`, total boundedness | `ResidualProcesses.CDFGeometry.quantile_covering_bound`, `ResidualProcesses.CDFGeometry.cdf_geometry_totally_bounded` | Proved | — |
| `lem:dyadic-modulus` | tail `(96k+160)2^{-k}` with probability `60·2^{-k}`, finite `T` | `ResidualProcesses.GaussianChaining.finite_gaussian_modulus`, `ResidualProcesses.GaussianChaining.modulus_budget_eq`, `ResidualProcesses.GaussianChaining.modulus_failure_eq` | Proved | — |
| | countable `T` (outer probability) | `ResidualProcesses.GaussianRegularity.countable_gaussian_modulus` | Proved | — |
| | finitely many patterns; measurability of the modulus event; oracle indicator processes | `ResidualProcesses.GaussianChaining.finite_pattern_gaussian_modulus`, `ResidualProcesses.GaussianLinear.projected_indicator_modulus` | Proved | — |
| `lem:finite-gaussian-limit` | `X_n ⇝ C^{1/2} Z` | `ResidualProcesses.MixedGaussianLimits.distribution_limit_of_factor_laws` | Proved | — |
| | consistency; countable process | `ResidualProcesses.MixedGaussianConstruction.mixed_family_projective`, `ResidualProcesses.MixedGaussianConstruction.exists_countable_mixed_gaussian` | Proved | — |
| `lem:constructed-functional` | finite laws + equicontinuity ⇒ measurable tight limit with uniformly continuous paths (cited from van der Vaart–Wellner in the paper; constructed explicitly in Lean) | `ResidualProcesses.PrecompactFunctionalLimits.exists_precompact_functional_limit` | Proved | — |
| `lem:localized-geometries` | countably many geometries | `ResidualProcesses.LocalizedGeometry.exists_localized_functional_limit` | Proved | — |
| `lem:tight-finite-approximation` | compact `K ⊂ ℓ∞(T)` | `ResidualProcesses.CompactPathApproximation.compact_uniform_finite_approximation` | Proved | — |
| | tight element; several coefficient paths | `ResidualProcesses.CompactPathApproximation.tight_finite_approximation`, `ResidualProcesses.CompactPathApproximation.tight_vector_finite_approximation` | Proved | — |
| | `X_n ⇝ Y` ⇒ finite approximation | `ResidualProcesses.OuterApproximation.finite_approximation_of_outer_limit` | Proved | — |
| | converse | `ResidualProcesses.TightFiniteLimits.functional_limit_of_finite_approximation` | Proved | — |
| | the bounded-Lipschitz portmanteau step used in the converse (van der Vaart–Wellner Theorem 1.3.4) | `ResidualProcesses.OuterWeakConvergence.bounded_continuous_limit_of_lipschitz`, `ResidualProcesses.OuterWeakConvergence.test_asymptotic_measurability` | Proved | — |
| `lem:anchored-supremum` | diameter bound for Gaussian linear processes (countable index, finitely many patterns, continuous coefficients) and the anchored supremum bound | `ResidualProcesses.AnchoredSupremum.linear_diameter_tail_countable`, `ResidualProcesses.AnchoredSupremum.linear_diameter_tail_patterns`, `ResidualProcesses.AnchoredSupremum.linear_diameter_tail_continuous`, `ResidualProcesses.AnchoredSupremum.sup_tail_of_diameter_tail`, `ResidualProcesses.AnchoredSupremum.sup_tail_of_diameter_tail_limit` | Proved | — |
| | the conditional supremum tails of the leading secondary processes (`O_S` and `F`, indicator and smooth weights) | `ResidualProcesses.AnchoredSupremum.leading_projected_sup_tail`, `ResidualProcesses.AnchoredSupremum.leading_whitened_sup_tail`, `ResidualProcesses.AnchoredSupremum.leading_smooth_projected_sup_tail`, `ResidualProcesses.AnchoredSupremum.leading_smooth_whitened_sup_tail` | Proved | — |
| `lem:marked-supremum` | tail bound `96k+160`, `60·2^{-k}` | `ResidualProcesses.GaussianSupremum.marked_cdf_sup_tail` | Proved | — |
| | `‖Z_m‖, ‖Z̃_m‖ = O_p(1)` | `ResidualProcesses.PairedScale.marked_cdf_sup_bounded`, `ResidualProcesses.PairedScale.centered_cdf_sup_bounded` | Proved | — |

## Results the paper now cites or states without a number

These were numbered lemmas in an earlier version of the paper and remain
checked.

| Former label / current location | Lean theorem(s) |
| --- | --- |
| `lem:outer-BL` (now cited as van der Vaart–Wellner Theorem 1.3.4; used in the proofs of `thm:estimated`, `lem:tight-finite-approximation` and `prop:pvalues`) | `ResidualProcesses.OuterWeakConvergence.bounded_continuous_limit_of_lipschitz`, `ResidualProcesses.OuterWeakConvergence.test_asymptotic_measurability` |
| `lem:countable-regularity` (countable indices and continuous extension; now part of `lem:dyadic-modulus` and of the proof of `thm:oracle`) | `ResidualProcesses.GaussianRegularity.countable_gaussian_modulus`, `ResidualProcesses.GaussianRegularity.ae_uniform_modulus`, `ResidualProcesses.ContinuousVersion.exists_gaussian_continuous_version`, `ResidualProcesses.ContinuousVersion.continuous_law_tight` |
| `lem:brownian-construction` (Brownian motion and bridge; now a paragraph of Section 5) | `ResidualProcesses.BrownianConstruction.exists_continuous_brownian`, `ResidualProcesses.BrownianProperties.eval_covariance`, `ResidualProcesses.BrownianProperties.exists_continuous_bridge`, `ResidualProcesses.BrownianProperties.bridge_covariance`, `ResidualProcesses.BrownianProperties.paired_path_law_tight`, `ResidualProcesses.BrownianProperties.exists_paired_bridge_candidate` |
| (M1)–(M2): the model in conditional-residual form, from primitive random effects and errors | `ResidualProcesses.PairedModel.paired_model_conditions` and the modules listed under entry 1 of `STATEMENT_CHANGES.md` |

## Unnumbered claims in the running text that are also checked

| Claim (location in the paper) | Lean theorem(s) |
| --- | --- |
| Indicator paths are right-continuous with discontinuities only at fitted values (Section 3, preamble) | `ResidualProcesses.TextFacts.indicatorProcess_rightContinuous`, `ResidualProcesses.TextFacts.indicatorProcess_discontinuities_subset_range` |
| (O2) in matrix form is equivalent to entrywise convergence ((O2)) | `ResidualProcesses.TextFacts.tendstoInMeasure_matrix_iff_entries` |
| (O2) forces the limiting finite covariance matrices to be positive semidefinite | `ResidualProcesses.CovarianceLimitPSD.limit_kernel_posSemidef` |
| Band confinement of indicator disagreements; entries in `{−1,0,1}` (Section 4.2) | `ResidualProcesses.TextFacts.threshold_sub_mem`, `ResidualProcesses.TextFacts.band_of_threshold_ne`, `ResidualProcesses.TextFacts.card_disagreements_div_le`, `ResidualProcesses.TextFacts.abs_indicatorProcess_sub_le` |
| For `O_S` only the scale changes in (E4); scale consistency and a bounded projected process give (E4) (Section 4.2) | `ResidualProcesses.TextFacts.scale_remainder_norm`, `ResidualProcesses.TextFacts.scale_remainder_small` |
| The quintic weight is Lipschitz with constant `15λ/8`; uniform weight-perturbation bound (Section 4.2) | `ResidualProcesses.TextFacts.sigma_lipschitzWith`, `ResidualProcesses.TextFacts.sigma_perturbation_bound` |
| BLUP level-sum identity `H_S e = Σ_{l∈S} Z_l Λ_l Z_lᵀ V⁻¹ e`, `V = I + Σ_l Z_l Λ_l Z_lᵀ` (Section 2.1) | `ResidualProcesses.SmoothInstances.predictor_level_sum`, `ResidualProcesses.SmoothInstances.relative_covariance_level_sum` |
| With `σ_∞ = 1{x ≤ 0}` the smooth definitions reduce to the indicator ones (Section 2.2) | `ResidualProcesses.SmoothInstances.raw_process_indicator`, `ResidualProcesses.SmoothInstances.raw_mean_indicator`, `ResidualProcesses.SmoothInstances.raw_metric_indicator`, `ResidualProcesses.SmoothInstances.raw_secondary_kernel_indicator`, `ResidualProcesses.SmoothInstances.process_reduction` |
| (S4) domination from the fitted excess `η̂_n^a →_p 0`, `ζ̂ = η̂`, indicator and smooth weights (Section 4.4) | `ResidualProcesses.SecondarySufficient.projected_indicator_S4_of_excess`, `ResidualProcesses.SecondarySufficient.whitened_indicator_S4_of_excess_ae`, `ResidualProcesses.SecondarySufficient.projected_smooth_S4_of_excess`, `ResidualProcesses.SecondarySufficient.whitened_smooth_S4_of_excess` |
| Exact GLS score expansion; Chebyshev bound; conditional tightness from the trace bound (eq. trace-bound; see `STATEMENT_CHANGES.md` entry 14) | `ResidualProcesses.SecondarySufficient.root_score_exact`, `ResidualProcesses.SecondarySufficient.root_score_tail`, `ResidualProcesses.SecondarySufficient.gls_score_S1_of_trace_bound`, `ResidualProcesses.SecondarySufficient.gls_score_conditional_tight_of_bounded` |
| A Lipschitz-type modulus `‖A_n(t)−A_n(s)‖² ≤ Cρ₀² + o_p(1)` gives a.s. uniformly continuous paths of the limit coefficient (Section 4.4) | `ResidualProcesses.SecondarySufficient.limit_uniformContinuous_of_lipschitz_bound`, `ResidualProcesses.SecondarySufficient.vector_limit_uniformContinuous_of_lipschitz_bound` |
| The projection is measurable across changes of rank (eq. projection-regularization); square roots and inverses are measurable | `ResidualProcesses.ProjectionMeasurability.regularized_matrix_tendsto`, `ResidualProcesses.ProjectionMeasurability.residual_projection_measurable` |

## Not formalized

Every numbered result of `source-baseline.tex`, of the current main paper and
of the current supplement is formalized; differences of hypotheses, conclusions
or proof route are recorded in `STATEMENT_CHANGES.md`.

Also not formalized: the sufficiency
of nested designs for (B), the shrinkage- and whitening-coefficient rates in
balanced crossed layouts, the second-order expansion of the BLUP map for
unbalanced crossed designs, the Chernoff justification of (D_{1/4}) and the
cited ML/REML rates behind `prop:ml-reml` (the random-intercept and the
balanced crossed instances are formalized), the literature-based Section 4.5 (independent-row representation,
Kosorok's theorem, the finite-groups augmentation, Davezies' normalization),
the entropy-integral modulus `φ(r)` quoted from van der Vaart–Wellner in
the proof of `thm:secondary` (the Lean proof uses the dyadic chaining bound
instead), and prose claims without a mathematical statement; see `NOTES.md`.

## Checks

From `Lean/`, `./check.sh` runs `lake build` and then `audit.py`.

`audit.py` prints `#print axioms` for every project theorem and fails if
any of the following holds:

- a theorem depends on an axiom other than `propext`, `Classical.choice`
  and `Quot.sound` (the placeholder axiom included);
- a name in this map is not a project theorem;
- a theorem-like label of `source-baseline.tex` is missing from this map.

## Implemented statistics: fitted grid and complete indicator ties (2026-10-05)

| Paper label | Part | Lean theorem(s) | Status | Changes |
| --- | --- | --- | --- | --- |
| `lem:implemented-indicator` | Every tie block has its full endpoint; exact whole-line KS and raw empirical CvM with multiplicities | `ResidualProcesses.TiedIndicatorStatistics.threshold_iff_prefix`, `ResidualProcesses.TiedIndicatorStatistics.groupedPrefix_eq_threshold`, `ResidualProcesses.TiedIndicatorStatistics.ks_eq_sorted_prefix_max`, `ResidualProcesses.TiedIndicatorStatistics.cvm_eq_sorted_prefix_average`, `ResidualProcesses.TiedIndicatorStatistics.cvm_eq_multiplicity_average` | Proved | 22 |
| | Simultaneous permutation invariance and original projected-process bridges | `ResidualProcesses.TiedIndicatorStatistics.thresholdProcess_permutation`, `ResidualProcesses.TiedIndicatorStatistics.ks_permutation`, `ResidualProcesses.TiedIndicatorStatistics.groupedCvm_permutation`, `ResidualProcesses.TiedIndicatorStatistics.ks_eq_projected_path_norm`, `ResidualProcesses.TiedIndicatorStatistics.groupedCvm_eq_projected_functional` | Proved | 22 |
| | Anchor-inclusive singleton-window guard for a finite smoothing prefix shortcut | `ResidualProcesses.TiedIndicatorStatistics.forwardWindow_card_le_one_iff`, `ResidualProcesses.TiedIndicatorStatistics.future_in_window_forces_card_ge_two`, `ResidualProcesses.TiedIndicatorStatistics.finite_smoothing_eq_prefix_of_singleton_windows` | Proved | 22 |
| `lem:implemented-indicator` (following implementation paragraph) | Deterministic row evaluation; exact duplicate rows share one value, unique rows stay unchanged, and canonicalisation is the identity for exact evaluation | `ResidualProcesses.TiedIndicatorStatistics.rowEvaluation_equal`, `ResidualProcesses.TiedIndicatorStatistics.canonicalRowEvaluation_unique`, `ResidualProcesses.TiedIndicatorStatistics.canonicalRowEvaluation_duplicate`, `ResidualProcesses.TiedIndicatorStatistics.canonicalRowEvaluation_equal_rows`, `ResidualProcesses.TiedIndicatorStatistics.canonicalRowEvaluation_eq_of_exact`, `ResidualProcesses.TiedIndicatorStatistics.linearPredictor_equal_rows` | Proved | 23 |
| `lem:implemented-indicator` (following implementation paragraph) | Zero cellwise mark sums annihilate every cell-constant weight, including indicator and smooth paths; this exposes saturated-design degeneracy | `ResidualProcesses.TiedIndicatorStatistics.cellwise_weighted_sum_zero`, `ResidualProcesses.TiedIndicatorStatistics.thresholdProcess_zero_of_cell_sums`, `ResidualProcesses.TiedIndicatorStatistics.smoothProcess_zero_of_cell_sums` | Proved | 23 |
| `lem:sampled-ks` | Covering/modulus bound and primary/conditional grid-to-support approximation | `ResidualProcesses.SampledKolmogorovSmirnov.grid_statistic_abs_sub_le`, `ResidualProcesses.SampledKolmogorovSmirnov.grid_statistic_approximation`, `ResidualProcesses.SampledKolmogorovSmirnov.grid_statistic_conditional_approximation` | Proved | 22 |
| | Literal finite smooth sums, grid maximum and sufficient raw-CDF coverage certificate | `ResidualProcesses.SampledKolmogorovSmirnov.smooth_grid_value`, `ResidualProcesses.SampledKolmogorovSmirnov.smooth_grid_statistic_le_iff`, `ResidualProcesses.SampledKolmogorovSmirnov.smooth_grid_approximation`, `ResidualProcesses.SampledKolmogorovSmirnov.coverage_of_raw_cdf_convergence` | Proved | 22 |
| `prop:implemented-pvalues` | Sampled KS primary and conditional limits and ideal p-value uniformity | `ResidualProcesses.SampledKolmogorovSmirnov.sampled_primary_limit`, `ResidualProcesses.SampledKolmogorovSmirnov.sampled_conditional_limit`, `ResidualProcesses.SampledKolmogorovSmirnov.sampled_pvalue_uniform` | Proved | 22 |
| | Exact empirical integral, stored RSS normalization, and rank/count equivalence with squared empirical CvM | `ResidualProcesses.ImplementedCvM.gridSquare_eq_integral`, `ResidualProcesses.ImplementedCvM.smooth_gridSquare_formula`, `ResidualProcesses.ImplementedCvM.gridRSS_eq_sqrt_mul_gridRoot`, `ResidualProcesses.ImplementedCvM.gridRSS_le_iff`, `ResidualProcesses.ImplementedCvM.gridRSS_mc_count_eq` | Proved | 22 |
| | Raw-cdf route: primary and conditional squared/root limits and stored-RSS ideal p-value uniformity | `ResidualProcesses.ImplementedCvM.gridSquare_primary_from_raw_cdf`, `ResidualProcesses.ImplementedCvM.gridRoot_primary_from_raw_cdf`, `ResidualProcesses.ImplementedCvM.gridSquare_conditional_from_raw_cdf`, `ResidualProcesses.ImplementedCvM.gridRoot_conditional_from_raw_cdf`, `ResidualProcesses.ImplementedCvM.gridRSS_pvalue_uniform` | Proved | 22 |
| | Ordinary-distance route under explicit empirical-integration condition: primary, conditional, squared/root and calibrated stored RSS; atoms permitted in ordering law | `ResidualProcesses.ImplementedCvM.gridSquare_primary_euclidean`, `ResidualProcesses.ImplementedCvM.gridRoot_primary_euclidean`, `ResidualProcesses.ImplementedCvM.gridSquare_conditional_euclidean`, `ResidualProcesses.ImplementedCvM.gridRoot_conditional_euclidean`, `ResidualProcesses.ImplementedCvM.gridRSS_pvalue_uniform_euclidean` | Proved | 22 |
| | Fixed-B scalar rank limit after the ideal p-value limit | `ResidualProcesses.MonteCarlo.mc_rejection_limit` | Proved by composition with the preceding scalar calibration; conditional iid draws required | 22 |

These proofs identify exact-real finite statistics and their conditional limit laws.
They do not verify the Julia compiler, SIMD evaluation, floating-point roundoff,
or every design-specific convergence hypothesis. The min-p/relative-scale results
newly introduced in `paper1_B` remain outside this source's formalized claims.

## Biometrika draft (paper1_A): the data-driven scale

The following statements are not in `paper.tex`; they are the new results of
`paper1_A/supplement.tex`, Section S7 (the data-driven smoothing scale and the
statistics as computed by the implementation).  Labels refer to that
supplement.  The grid-statistic, implemented-CvM and tie files
(`SampledKolmogorovSmirnov.lean`, `ImplementedCvM.lean`,
`TiedIndicatorStatistics.lean`) are listed in their own section above where
present.

| Supplement label | Part | Lean theorem(s) | Status |
| --- | --- | --- | --- |
| Lemma S-ties (`lem:ties`) | (i) at most `k` indices of rank `≤ k` | `ResidualProcesses.DataDrivenRanks.card_lowRanks_le` | Proved |
| | (ii) at least `k + 1 − g` indices of rank `≤ k` under tie classes of size `≤ g` | `ResidualProcesses.DataDrivenRanks.card_lowRanks_ge` | Proved |
| | (iii) tie classes of the min-`p` combination have at most `|C|` members | `ResidualProcesses.DataDrivenRanks.tieClass_card_le_of_min` | Proved |
| Lemma S-exchangeable (`lem:exchangeable`) | `(k+1−g)/(B+1) ≤ P(rank ≤ k) ≤ k/(B+1)` for a permutation-invariant law | `ResidualProcesses.DataDrivenRanks.exchangeable_rank_bounds`, `ResidualProcesses.DataDrivenRanks.measurable_rank`, `ResidualProcesses.DataDrivenRanks.rank_comp` | Proved |
| Section S7.3, weight facts (eq. `g-bump`, `g-monotone`, `weight-lipschitz-scale`) | scale derivative `∂_λ σ_λ(x) = λ⁻¹ g(λx)` | `ResidualProcesses.DataDrivenWeight.hasDerivAt_sigma_scale`, `ResidualProcesses.DataDrivenWeight.scale_derivative_eq` | Proved |
| | `|p̃'| ≤ 15/8`, `p̃` Lipschitz, scale-Lipschitz bound for `σ_λ` | `ResidualProcesses.DataDrivenWeight.abs_baseFirst_le`, `ResidualProcesses.DataDrivenWeight.base_lipschitzWith`, `ResidualProcesses.DataDrivenWeight.abs_sigma_scale_sub_le` | Proved |
| | bounds, derivative, Lipschitz property and scale-Lipschitz bound of `g` | `ResidualProcesses.DataDrivenWeight.abs_g_le`, `ResidualProcesses.DataDrivenWeight.g_nonpos`, `ResidualProcesses.DataDrivenWeight.gDeriv_eq_poly`, `ResidualProcesses.DataDrivenWeight.g_lipschitzWith`, `ResidualProcesses.DataDrivenWeight.abs_g_scale_sub_le` | Proved |
| | decomposition `g(λx) = g_*(w_low(x) − w_high(x))` into two smoothing weights | `ResidualProcesses.DataDrivenWeight.g_monotoneOn`, `ResidualProcesses.DataDrivenWeight.neg_g_monotoneOn`, `ResidualProcesses.DataDrivenWeight.gStar_eq`, `ResidualProcesses.DataDrivenWeight.g_scale_eq`, `ResidualProcesses.DataDrivenWeight.scale_derivative_decomposition` | Proved |
| Lemma S-scale, asymptotic assembly; Lemma S-joint; Theorem S-data-driven; Theorem S-adaptive; Lemma S-equi | — | — | Not formalised |

## Revision checks (2026-10-08)

- `ResidualProcesses.RevisionChecks.crossed_scaled_variance`: exact observation-normalised grand-mean variance identity.
- `ResidualProcesses.RevisionChecks.crossed_scaled_variance_lower`: lower bound identifying the rate obstruction.
- `ResidualProcesses.RevisionChecks.nested_variance_inverse`: inversion of the nested orthogonal coordinate variances.
- `ResidualProcesses.RevisionChecks.zero_weight_statistic`: symmetric matrix annihilation implies a zero weighted statistic.

The new nested process limit, paired convolution extension, arbitrary-random-effect oracle extension, finite-grid and quadratic-alternative asymptotic assemblies are written proofs in sections/worked-extensions.tex, not fully formalised theorems. The old balanced-crossed module is conditional on its stated coefficient rates; it does not prove ML/REML satisfies them.

## Dense crossed follow-up (8 October 2026)

The full new radial-conditioning and dense crossed ML/REML process arguments
are written in `sections/crossed-theory.tex` in the paper folder. They are not
claimed as fully formalised. Three additional component lemmas are checked in
`ResidualProcesses/RevisionChecks.lean`:

- `ResidualProcesses.RevisionChecks.projected_contrast_removal`: projection
  after refitting the orthogonal fixed contrast.
- `ResidualProcesses.RevisionChecks.crossed_ml_error_bounds`: error-variance
  score bounds, conditional on the stated exact score equation.
- `ResidualProcesses.RevisionChecks.crossed_ml_factor_bounds`: group-eigenvalue
  score bounds, conditional on the stated exact score equation.

The likelihood-to-score derivation, existence/interiority, spherical conditional
law, empirical-product limits, tightness and statistic/rank transfer remain
written proofs. The whole-project audit now checks 2355 theorem declarations.

The three-point crossed F calibration and crossed omitted-quadratic consistency
corollaries are also written proofs only; the indicator F claim concerns grid
statistics rather than uniform convergence of randomly shifted step paths.

## Contained-design projected calibration follow-up (8 October 2026)

sections/projected-ml-reml.tex contains new written proofs of noise-variance
consistency, conditional sufficiency, uniform Gaussian statistic continuity,
ML/REML calibration, layout applicability and an optional exact spherical
calibration. Their full probabilistic arguments are not formalised.
The following components are checked in RevisionChecks.lean:

- `ResidualProcesses.RevisionChecks.noise_objective_minimum`: the scalar
  likelihood lower bound is minimised at its empirical variance.
- `ResidualProcesses.RevisionChecks.noise_objective_strict`: the minimum
  is strict at every other positive argument.
- `ResidualProcesses.RevisionChecks.contained_fixed_effect_removal`: any
  fixed-effect estimate disappears from projected residuals when PX=0.

The current complete audit covers 2358 theorem declarations; this count
must not be interpreted as a full formal proof of the new calibration theorem.

## General conditional calibration and whitening (8 October 2026)

The full arguments in sections/conditional-calibration.tex remain written
mathematics. In particular, the finite-B cdf bound, general grid approximation,
partial-GLS information argument, normalised finite-grid anti-concentration
and balanced random-coefficient F theorem are not fully formalised.

- `ResidualProcesses.RevisionChecks.pure_error_operator_split`: residual
  operator split into a pure-error projection and its complement.
- `ResidualProcesses.RevisionChecks.secondary_covariance_split`: exact
  secondary covariance split for an operator fixing the pure-error space.

The local audit covers 2360 theorem declarations. Root-specific F results use
the principal symmetric whitener. The historical numerical Cholesky F_C
variant must not be identified with it merely from a whitening identity.

## Omitted-structure written extension (9 October 2026)

The five new statements in `sections/random-structure-power.tex` are written
proofs, not additional fully formalised Lean theorems. Their matrix-removal
steps use the same algebra represented by
`ResidualProcesses.RevisionChecks.contained_fixed_effect_removal`,
`ResidualProcesses.RevisionChecks.projected_contrast_removal` and
`ResidualProcesses.RevisionChecks.pure_error_operator_split`.
The working-covariance comparison also uses the scalar minimum and strictness
already mapped above. Chi-square laws, misspecified ML/REML consistency,
variance-driven power and the local-power limits have not been formalised.
Dense checks in `numerical/verify_random_structure_math.py` provide independent
numerical checks of their matrix and likelihood identities, not proofs of
these probability statements. The Lean source is unchanged by this extension.

## Covariance-rate F bridge (9 October 2026)

The five new statements in `sections/covariance-stability.tex` have written
proofs only: `lem:relative-root-stability`, `lem:uniform-F-replacement`,
`thm:covariance-rate-F`, `lem:fixed-rank-nondegeneracy`, and
`cor:continuous-prediction-F`. The local Lean source has not changed.
In particular, the resolvent derivative, VC covering and Gaussian entropy
arguments, growing-B cdf transfer and fixed-codimension trace bounds are not newly
formalised. The separate NumPy checker verifies finite matrix identities
and inequalities, not these asymptotic probability statements.

## Covariance boundaries and projected grids (9 October 2026)

The following additions in `sections/boundaries-and-grids.tex` have written
proofs, not fully formalised Lean counterparts:

- `thm:relative-boundary-F`: relative observation-covariance control, including
  singular true random-effect components.
- `cor:balanced-boundary-F`: ML/REML relative covariance consistency in balanced
  crossed and one-level random-intercept designs, including zero components.
- `lem:cell-grid-nondegeneracy`: explicit within-cell contrast lower bounds for
  maximum and average empirical-grid variance.
- `cor:unbalanced-intercept-O`: primitive full-O calibration with unbalanced
  observed intercept cells and a nonzero fixed slope.

The existing scalar likelihood and projection lemmas remain relevant algebraic
components. They do not establish these additional probability conclusions.
The 4431 checks in `numerical/verify_boundaries_grids_math.py` independently
verify finite matrix identities and inequalities, not a formal asymptotic proof.
Lean theorem sources are unchanged; the latest complete audit remains 2360.

## Omitted crossed slopes (9 October 2026)

The three additions in `sections/omitted-slope-power.tex` have written proofs:

- `lem:omitted-slope-fit`: spectral likelihood, misspecified ML/REML noise
  limit and independent conditional residual directions.
- `thm:omitted-slope-diagnostics`: local Gaussian comparison, nondegenerate
  slope-grid variance, ordering-dependent consistency/conservatism and
  symmetric-root F's scalar law.
- `prop:slope-targeted`: exact slope-variance test and finer local detection.

The existing projection and scalar likelihood lemmas are component algebra,
not full proofs of these probability statements. No Lean theorem source was
changed. The corrected audit now verifies 2360 distinct theorem names,
including a primed name truncated by the historical parser. Two parser
regressions accompany the fresh complete axiom audit. The 10504 separate
NumPy checks and 825-assertion Julia suite check finite numerical properties;
they do not constitute formalisation of the new asymptotics.

## Prediction consistency and random-slope grids (9 October 2026)

`lem:likelihood-prediction` and `cor:random-slope-grid` in
`sections/prediction-grid.tex` initially had written proofs only. The first derives
full realised-mean prediction consistency from a likelihood comparison; the
second transfers cell-slope activity to fitted-grid nondegeneracy. The 1752
separate NumPy checks verify finite identities/bounds, not probability limits.
At that stage, Lean theorem sources and the corrected 2360-theorem audit
were unchanged. The formal extension below supersedes that coverage status.

## Level-specific prediction grids (9 October 2026)

`lem:component-prediction` and `cor:level-grid` in `sections/level-grids.tex`
are written proofs. They establish exact within-factor BLUP centering,
component recovery under a weighted additive-design bound, explicit
two-way graph sufficient conditions and primitive subset-grid calibration.
The subset target includes sample means of unselected factors. Neither
the complete design argument nor its probability transfer is formalised
in this Lean project. The independent NumPy checker has 2195 finite
checks, including singular fits, 576 subset comparisons and weak-link/
nested counterexamples. It is not a probability-limit proof. Lean sources
and the retained 2360-distinct-theorem audit were unchanged at that stage.
The formal extension below supersedes that coverage status.

## Likelihood and prediction formal extension (9 October 2026)

This extension adds 50 proved theorems in four local modules. They are
components of `lem:projected-noise`, `lem:likelihood-prediction` and
`lem:component-prediction`; **none of these full manuscript statements is
newly classified as completely formalised**. The corollaries
`cor:random-slope-grid` and `cor:level-grid` also remain written proofs.

The probability results use outer-probability convergence under triangular
sampling laws. They derive fitted-scale consistency and vanishing structured
residual energy from a finite likelihood comparison, without assuming either
conclusion. The moment assembly requires explicit integrability and moment
limits, rather than assuming the resulting estimators are consistent.

The matrix assembly uses actual fitted covariance matrices and predictions,
not abstract functions named after them. It derives the prediction bound and
projected-noise convergence. Its likelihood comparison and residual-energy
consistency are still inputs. Gaussian dimensions may vary: identical laws
explicitly transport the canonical finite Gaussian vectors to the sampling
space. The determinant result uses actual matrix rank and trace and includes
zero rank and singular positive semidefinite components.

For component recovery, the actual GLS normal equation implies zero sum of
the group BLUPs even for singular fitted component covariance. The corrected
partial target retains the sample means of omitted factors. Recovery is
conditional on the paper's explicit stable-design inequality; the graph
spectral-gap sufficient conditions are not formalised here.

Remaining sampling-model obligations:

1. Derive the ML and orthonormal-contrast REML objective decompositions and
   the finite fitted-versus-true comparison for the selected approximate
   optimiser, including the normalisations n and n-p.
2. Derive the pure-error residual-energy moment/concentration input and
   the true-covariance candidate quadratic moment from the primitive sampling
   assumptions, including non-Gaussian finite-covariance random effects.
3. Connect the general combined-design projector to every invariance
   hypothesis of the matrix assembly, and assemble the preceding pieces.
4. Formalise the graph/marginal sufficient conditions, vector component-error
   parameterisation, slope activity and fitted-grid nondegeneracy transfer.
5. Formalise conditional Gaussian radius/direction laws, uniform statistic
   anti-concentration and the fixed/growing-B calibration assembly.

See `../revision/lean-prediction-followup.txt` for checks and review of scope.
The following complete list makes every new theorem name part of the map
audit, including auxiliary results.

### LikelihoodPrediction.lean

- `ResidualProcesses.LikelihoodPrediction.small_of_norm_le_ae`
- `ResidualProcesses.LikelihoodPrediction.small_congr_ae`
- `ResidualProcesses.LikelihoodPrediction.constant_bounded`
- `ResidualProcesses.LikelihoodPrediction.bounded_of_converges`
- `ResidualProcesses.LikelihoodPrediction.continuous_transfer`
- `ResidualProcesses.LikelihoodPrediction.add_converges`
- `ResidualProcesses.LikelihoodPrediction.mul_converges`
- `ResidualProcesses.LikelihoodPrediction.small_of_integral_abs`
- `ResidualProcesses.LikelihoodPrediction.rank_log_penalty`
- `ResidualProcesses.LikelihoodPrediction.square_root_gap`
- `ResidualProcesses.LikelihoodPrediction.gap_nonneg`
- `ResidualProcesses.LikelihoodPrediction.gap_controls_ratio`
- `ResidualProcesses.LikelihoodPrediction.small_of_square_bound`
- `ResidualProcesses.LikelihoodPrediction.variance_consistency_of_gap`
- `ResidualProcesses.LikelihoodPrediction.likelihood_comparison`
- `ResidualProcesses.LikelihoodPrediction.prediction_consistency`
- `ResidualProcesses.LikelihoodPrediction.prediction_consistency_of_moments`

### ComponentPrediction.lean

- `ResidualProcesses.ComponentPrediction.gls_score_zero`
- `ResidualProcesses.ComponentPrediction.blup_group_sum_zero`
- `ResidualProcesses.ComponentPrediction.centered_subset_target`
- `ResidualProcesses.ComponentPrediction.energy_nonneg`
- `ResidualProcesses.ComponentPrediction.square_sum_le`
- `ResidualProcesses.ComponentPrediction.subset_point_bound`
- `ResidualProcesses.ComponentPrediction.subset_energy_bound`
- `ResidualProcesses.ComponentPrediction.stable_subset_bound`
- `ResidualProcesses.ComponentPrediction.three_profile_energy`
- `ResidualProcesses.ComponentPrediction.subset_consistency`

### PredictionMatrices.lean

- `ResidualProcesses.PredictionMatrices.sqNorm_nonneg`
- `ResidualProcesses.PredictionMatrices.sqNorm_eq_dot`
- `ResidualProcesses.PredictionMatrices.sqNorm_sub_le`
- `ResidualProcesses.PredictionMatrices.sqNorm_smul`
- `ResidualProcesses.PredictionMatrices.inverse_correction_bound`
- `ResidualProcesses.PredictionMatrices.prediction_identity`
- `ResidualProcesses.PredictionMatrices.prediction_in_range`
- `ResidualProcesses.PredictionMatrices.inverse_commutes`
- `ResidualProcesses.PredictionMatrices.prediction_error_identity`
- `ResidualProcesses.PredictionMatrices.full_prediction_bound`
- `ResidualProcesses.PredictionMatrices.gaussian_projection_energy`
- `ResidualProcesses.PredictionMatrices.gaussian_projection_energy_integrable`
- `ResidualProcesses.PredictionMatrices.projection_trace_rank`
- `ResidualProcesses.PredictionMatrices.gaussian_projection_energy_rank`
- `ResidualProcesses.PredictionMatrices.gaussian_projection_small`
- `ResidualProcesses.PredictionMatrices.matrix_prediction_consistency`

### LowRankDeterminant.lean

- `ResidualProcesses.LowRankDeterminant.log_tangent`
- `ResidualProcesses.LowRankDeterminant.sum_log_le`
- `ResidualProcesses.LowRankDeterminant.sum_log_one_add_le`
- `ResidualProcesses.LowRankDeterminant.det_one_add_smul`
- `ResidualProcesses.LowRankDeterminant.logdet_spectral`
- `ResidualProcesses.LowRankDeterminant.logdet_rank_trace_bound`
- `ResidualProcesses.LowRankDeterminant.normalized_logdet_tends_to_zero`


## Submission-completion foundations (9 October 2026; in progress)

These components extend the preceding scope record. ML profiling, covariance
splits, the infimum-based comparison and primitive sampling moments are now
proved for the stated finite matrices. The residual energy concentration is
proved from Gaussian coordinate laws in growing dimension. The candidate
moment permits non-Gaussian, centred finite-covariance random effects.
The combined projector has rank at most rank(Z)+p.

At this first milestone the components did not reclassify a full manuscript
theorem. The subsequent ML/REML assembly entry below supersedes the outstanding
objective, moment and full-prediction obligations only. Conditional directions,
anti-concentration/calibration and design/component/extensions remain separate.
The new auxiliary proofs contribute to lem:projected-noise and
lem:likelihood-prediction; they do not discharge the other obligations by
renaming their assumptions.

### ProjectedLikelihood.lean

- `ResidualProcesses.ProjectedLikelihood.covariance_posDef`
- `ResidualProcesses.ProjectedLikelihood.covariance_symmetric`
- `ResidualProcesses.ProjectedLikelihood.mean_projection_symmetric`
- `ResidualProcesses.ProjectedLikelihood.mean_projection_idempotent`
- `ResidualProcesses.ProjectedLikelihood.mean_projection_fixes_design`
- `ResidualProcesses.ProjectedLikelihood.mean_projection_fixes_mean`
- `ResidualProcesses.ProjectedLikelihood.mean_projection_rank_bound`
- `ResidualProcesses.ProjectedLikelihood.mean_projection_fixes_component`
- `ResidualProcesses.ProjectedLikelihood.noise_covariance`
- `ResidualProcesses.ProjectedLikelihood.noise_inverse`
- `ResidualProcesses.ProjectedLikelihood.mean_covariance_commutes`
- `ResidualProcesses.ProjectedLikelihood.inverse_noise`
- `ResidualProcesses.ProjectedLikelihood.noise_residual`
- `ResidualProcesses.ProjectedLikelihood.noise_mean_orthogonal`
- `ResidualProcesses.ProjectedLikelihood.residual_quadratic_decomposition`
- `ResidualProcesses.ProjectedLikelihood.gls_quadratic_minimum`
- `ResidualProcesses.ProjectedLikelihood.logdet_covariance`
- `ResidualProcesses.ProjectedLikelihood.structured_quadratic_nonneg`
- `ResidualProcesses.ProjectedLikelihood.profiled_objective_decomposition`
- `ResidualProcesses.ProjectedLikelihood.candidate_objective_bound`
- `ResidualProcesses.ProjectedLikelihood.fitted_likelihood_comparison`
- `ResidualProcesses.ProjectedLikelihood.approximate_global_comparison`
- `ResidualProcesses.ProjectedLikelihood.profiled_objective_bounded_below`

### ProjectedMoments.lean

- `ResidualProcesses.ProjectedMoments.quadratic_integrable`
- `ResidualProcesses.ProjectedMoments.quadratic_expectation`
- `ResidualProcesses.ProjectedMoments.projected_coordinate_memLp`
- `ResidualProcesses.ProjectedMoments.projected_covariance`
- `ResidualProcesses.ProjectedMoments.candidate_quadratic_moment`
- `ResidualProcesses.ProjectedMoments.gaussian_square_memLp`
- `ResidualProcesses.ProjectedMoments.normal_square_mean`
- `ResidualProcesses.ProjectedMoments.normal_energy_variance`
- `ResidualProcesses.ProjectedMoments.normal_energy_mean`
- `ResidualProcesses.ProjectedMoments.normal_energy_memLp`
- `ResidualProcesses.ProjectedMoments.normal_energy_centered_square`
- `ResidualProcesses.ProjectedMoments.normal_energy_normalized_square`
- `ResidualProcesses.ProjectedMoments.normal_energy_converges`
- `ResidualProcesses.ProjectedMoments.complementary_projection_energy`
- `ResidualProcesses.ProjectedMoments.residual_energy_converges`
- `ResidualProcesses.ProjectedMoments.normal_vector_covariance`
- `ResidualProcesses.ProjectedMoments.normal_vector_coordinate_law`
- `ResidualProcesses.ProjectedMoments.independent_error_covariance`
- `ResidualProcesses.ProjectedMoments.independent_error_mean`
- `ResidualProcesses.ProjectedMoments.lmm_candidate_moment`
- `ResidualProcesses.ProjectedMoments.gaussian_projection_energy_positive`


## Complete low-rank likelihood and prediction assemblies

`lem:projected-noise` and `lem:likelihood-prediction` now have complete
sampling-to-conclusion assemblies:

- ML: `ResidualProcesses.MLPrediction.ml_noise_and_prediction_asymptotic`.
- REML: `ResidualProcesses.REMLPrediction.reml_noise_and_prediction_asymptotic`.

The conclusions are fitted noise-variance convergence and average squared
error of the actual GLS/BLUP full prediction tending to zero. The assumptions
are triangular probability laws, fixed full-column-rank fixed design, growing
observation dimension, rank(Z)/n tending to zero, a uniform O(n) covariance
trace bound, positive fixed noise scale, centred square-integrable random
contributions with the specified covariance and lying in col(Z), independent
standard Gaussian observation errors, a covariance family containing truth,
and actual profiled/contrast objective within an error o_p(n) of its infimum.
Random effects need not be Gaussian; fitted covariance components may be
singular. The Lean parameterisation uses the random contribution u=Zb directly;
it does not require invertibility or finite individual coefficients beyond
the finite covariance of that contribution. Probability convergence is in the
outer-probability sense used by the existing project.

No fitted-versus-true comparison, candidate moment, residual concentration,
combined-projector identity or contrast basis is assumed in these assemblies.
Those are all derived in imported proofs. The eventual pure-error dimension
is proved, and a finite-tail argument removes it as an additional hypothesis.
The fixed O(n) trace constant in Lean is the uniform-bound form of the paper's
O(n) condition (a finite prefix can be absorbed into the constant).

REML is defined by the actual Gaussian likelihood of orthonormal error
contrasts. `ContrastBasis` constructs the contrasts and proves their dimension
n-p. `REMLProjected` identifies the contrast quadratic with the actual profiled
GLS quadratic. No claim is made here that the conventional determinant-correction
formula has separately been verified in Lean; the equivalent contrast definition
is the one used by these manuscript proofs.

These two lemmas do not by themselves verify projected-sufficiency,
anti-concentration, rank calibration, component recovery or grid corollaries.
Their exact remaining obligations are still open.

Additional candidate integrability:

- `ResidualProcesses.ProjectedMoments.structured_quadratic_integrable`

### MLPrediction.lean

- `ResidualProcesses.MLPrediction.combined_rank_small`
- `ResidualProcesses.MLPrediction.contribution_rank_small`
- `ResidualProcesses.MLPrediction.eventually_pure_error_dimension`
- `ResidualProcesses.MLPrediction.pure_error_nonzero`
- `ResidualProcesses.MLPrediction.objective_on_family_bounded`
- `ResidualProcesses.MLPrediction.projected_sample`
- `ResidualProcesses.MLPrediction.mean_sample`
- `ResidualProcesses.MLPrediction.ml_noise_and_prediction`
- `ResidualProcesses.MLPrediction.small_shift_iff`
- `ResidualProcesses.MLPrediction.ml_noise_and_prediction_asymptotic`

### REMLProjected.lean

- `ResidualProcesses.REMLProjected.contrast_injective`
- `ResidualProcesses.REMLProjected.contrast_covariance_posDef`
- `ResidualProcesses.REMLProjected.contrast_annihilates_design`
- `ResidualProcesses.REMLProjected.contrast_covariance_form`
- `ResidualProcesses.REMLProjected.contrast_gls_precision`
- `ResidualProcesses.REMLProjected.contrast_gls_quadratic`
- `ResidualProcesses.REMLProjected.reml_objective_decomposition`
- `ResidualProcesses.REMLProjected.reml_candidate_bound`
- `ResidualProcesses.REMLProjected.reml_fitted_comparison`
- `ResidualProcesses.REMLProjected.reml_objective_bounded_below`
- `ResidualProcesses.REMLProjected.contrast_trace_le`

### ContrastBasis.lean

- `ResidualProcesses.ContrastBasis.contrast_matrix_orthonormal`
- `ResidualProcesses.ContrastBasis.contrast_matrix_spans`
- `ResidualProcesses.ContrastBasis.contrast_dimension`

### REMLPrediction.lean

- `ResidualProcesses.REMLPrediction.contrast_size_ratios`
- `ResidualProcesses.REMLPrediction.deterministic_converges`
- `ResidualProcesses.REMLPrediction.rescale_small`
- `ResidualProcesses.REMLPrediction.rescale_converges`
- `ResidualProcesses.REMLPrediction.reml_noise_and_prediction`
- `ResidualProcesses.REMLPrediction.reml_noise_and_prediction_canonical`
- `ResidualProcesses.REMLPrediction.reml_noise_and_prediction_asymptotic`


## Graph/marginal stability: growing two-way designs

The (SG) part of `lem:component-prediction` is fully proved as a finite
weighted-matrix inequality by `ResidualProcesses.GraphStability.two_way_spectral_stability`.
It takes the actual normalized centered cell matrix's Euclidean operator-norm
bound and the lower marginal masses, and derives the stated constant
min(1/2, gamma/(1+5/alpha)) for all unweighted-centered coefficient arrays.
The norm is that of the continuous linear map on Euclidean coordinates.
The cross-term inequality, mean shifts and energy decomposition are proved
from the matrix entries; they are not assumed. Missing cells are allowed.
The fixed-graph route and two-coordinate recovery are recorded below.
Slope activity and the grid-calibration corollary remain open.

### GraphStability.lean

- `ResidualProcesses.GraphStability.centered_mean`
- `ResidualProcesses.GraphStability.variance_nonneg`
- `ResidualProcesses.GraphStability.variance_decomposition`
- `ResidualProcesses.GraphStability.marginal_center_bound`
- `ResidualProcesses.GraphStability.spectral_gap_scalar`
- `ResidualProcesses.GraphStability.normalized_bilinear`
- `ResidualProcesses.GraphStability.weighted_norm`
- `ResidualProcesses.GraphStability.spectral_cross_bound`
- `ResidualProcesses.GraphStability.additive_energy_decomposition`
- `ResidualProcesses.GraphStability.two_way_spectral_stability`


## Fixed connected designs and centered component recovery

`lem:component-prediction`: the fixed two-way graph route is proved by
`ResidualProcesses.ConnectedDesign.uniform_connected_stability`. Its
premises are path connectivity of the limiting positive-weight graph,
nonnegative cell weights of mass one, fixed group counts and coordinate
convergence. Coercivity is derived from injectivity, not assumed.

`ResidualProcesses.ComponentRecovery.gls_component_recovery` proves the
exact two-coordinate (L+1)/kappa bound for actual GLS/BLUP coefficients.
It derives their centering and the correct partial target from group
averages; the full target is the original realised mean. The three-profile
energy identity is proved, and `ResidualProcesses.ComponentRecovery.component_consistency`
transfers full prediction convergence to partial predictions in triangular
arrays. The raw-observation incidence/count identity connecting this cell
energy to the ML/REML matrix prediction output, and the complete equally
weighted L-way design identity, are still explicit assembly obligations.
These components therefore do not yet mark the entire lemma fully verified.

### ConnectedDesign.lean

- `ResidualProcesses.ConnectedDesign.edge_constant`
- `ResidualProcesses.ConnectedDesign.connected_additive_kernel`
- `ResidualProcesses.ConnectedDesign.centered_map_injective`
- `ResidualProcesses.ConnectedDesign.design_norm_sq`
- `ResidualProcesses.ConnectedDesign.connected_coercivity`
- `ResidualProcesses.ConnectedDesign.marginal_energy_le_norm`
- `ResidualProcesses.ConnectedDesign.marginal_le_one`
- `ResidualProcesses.ConnectedDesign.connected_stability`
- `ResidualProcesses.ConnectedDesign.eventually_half_weights`
- `ResidualProcesses.ConnectedDesign.uniform_connected_stability`

### ComponentRecovery.lean

- `ResidualProcesses.ComponentRecovery.centered_sum`
- `ResidualProcesses.ComponentRecovery.centered_error_sum`
- `ResidualProcesses.ComponentRecovery.target_eq`
- `ResidualProcesses.ComponentRecovery.full_target_eq`
- `ResidualProcesses.ComponentRecovery.error_eq`
- `ResidualProcesses.ComponentRecovery.scalar_recovery_bound`
- `ResidualProcesses.ComponentRecovery.profile_energy_nonneg`
- `ResidualProcesses.ComponentRecovery.profile_energy_identity`
- `ResidualProcesses.ComponentRecovery.component_recovery_bound`
- `ResidualProcesses.ComponentRecovery.gls_blup_centered`
- `ResidualProcesses.ComponentRecovery.gls_component_recovery`
- `ResidualProcesses.ComponentRecovery.component_consistency`


## Observation designs, complete crossings and slope activity

`ResidualProcesses.ThreeProfileDesign.gls_raw_component_bound` now supplies
the raw-observation identity omitted from the preceding milestone. It builds
all equally repeated three-profile observations with arbitrary cell counts,
proves the fixed-design rank and group incidence sums, converts coefficient
energy to the exact average squared error, and connects summed BLUPs to
`PredictionMatrices.prediction`. No cell-level MSE identity is assumed.
`ResidualProcesses.BalancedDesign.complete_crossing_stability` proves the
constant-one (DS) identity for any finite number of equally weighted factors.
The final triangular sampling wrapper applying the actual ML/REML theorem
to this structured design remains a distinct assembly obligation.

For `cor:random-slope-grid` and `cor:level-grid`,
`ResidualProcesses.SlopeActivity.good_cells_in_probability` derives the
positive good-cell mass from slope activity, prediction-error convergence
and tight centre energy. `ResidualProcesses.SlopeActivity.activity_of_common_law`
derives activity from a common marginal law with no atom at zero;
`ResidualProcesses.SlopeActivity.activity_of_gaussian_marginals` includes
Gaussian and deterministic nonzero slopes. Derivation of the marginal law
from the actual independent coefficient vectors, varying-variance level
slopes, raw-grid contrast lower bounds, quantile-range control and final
calibration assembly are still open. These are component proofs.

### ThreeProfileDesign.lean

- `ResidualProcesses.ThreeProfileDesign.size_eq_card`
- `ResidualProcesses.ThreeProfileDesign.size_pos`
- `ResidualProcesses.ThreeProfileDesign.weight_nonneg`
- `ResidualProcesses.ThreeProfileDesign.weight_sum`
- `ResidualProcesses.ThreeProfileDesign.observation_energy`
- `ResidualProcesses.ThreeProfileDesign.fixed_design_mul`
- `ResidualProcesses.ThreeProfileDesign.fixed_design_injective`
- `ResidualProcesses.ThreeProfileDesign.group_design_sum`
- `ResidualProcesses.ThreeProfileDesign.group_design_mul`
- `ResidualProcesses.ThreeProfileDesign.mean_cell_signal`
- `ResidualProcesses.ThreeProfileDesign.full_mse_identity`
- `ResidualProcesses.ThreeProfileDesign.target_mean_cell_signal`
- `ResidualProcesses.ThreeProfileDesign.component_mse_identity`
- `ResidualProcesses.ThreeProfileDesign.prediction_mean_eq`
- `ResidualProcesses.ThreeProfileDesign.gls_raw_component_bound`

### BalancedDesign.lean

- `ResidualProcesses.BalancedDesign.centered_coordinate_sum`
- `ResidualProcesses.BalancedDesign.centered_cross_sum`
- `ResidualProcesses.BalancedDesign.sum_additive_sq`
- `ResidualProcesses.BalancedDesign.complete_crossing_stability`

### SlopeActivity.lean

- `ResidualProcesses.SlopeActivity.mass_eq_sum`
- `ResidualProcesses.SlopeActivity.mass_nonneg`
- `ResidualProcesses.SlopeActivity.mass_le_one`
- `ResidualProcesses.SlopeActivity.small_slope_or_error`
- `ResidualProcesses.SlopeActivity.good_mass_bound`
- `ResidualProcesses.SlopeActivity.quarter_good_mass`
- `ResidualProcesses.SlopeActivity.common_law_mass`
- `ResidualProcesses.SlopeActivity.smallballs_vanish`
- `ResidualProcesses.SlopeActivity.markov_nonnegative`
- `ResidualProcesses.SlopeActivity.activity_of_common_law`
- `ResidualProcesses.SlopeActivity.gaussian_no_atom_zero`
- `ResidualProcesses.SlopeActivity.activity_of_gaussian_marginals`
- `ResidualProcesses.SlopeActivity.good_cells_in_probability`


## Gaussian directions and likelihood information (submission revision)

The following modules derive Gaussian polar laws and the likelihood-summary
structure from primitives. GaussianPolar proves the independent standard-
normal product density, transports it through Euclidean and polar coordinates,
normalizes the angular marginal and proves that it is uniform and independent
of the radius. GaussianConditioning constructs the conditional spherical
kernel, including on the original sample space and after a measurable
transformation of the retained summary/radius. GaussianSubspaces derives the
orthonormal residual-coordinate law and its independence from the actual
structured mixed-model response, for arbitrary independent random effects
without moment assumptions. LikelihoodSummaries proves that both actual ML
and contrast REML objectives use only the structured response and residual
energy; its selection measurability theorem uses an explicit measurable
summary-selection rule and does not prove existence of an optimizer.

These are the probability and likelihood-information components of
`prop:projected-sufficiency` and `prop:general-conditional`. Complete primary-
mark, fitted-prediction and secondary-covariance assemblies must be identified
separately. Uniform anti-concentration and fixed/growing-B calibration are
still open; these components do not establish `thm:projected-calibration`.

### GaussianPolar.lean

- `ResidualProcesses.GaussianPolar.normal_product_density_nonneg`
- `ResidualProcesses.GaussianPolar.normal_product_withDensity`
- `ResidualProcesses.GaussianPolar.normal_product_radial`
- `ResidualProcesses.GaussianPolar.map_with_density`
- `ResidualProcesses.GaussianPolar.stdGaussian_withDensity`
- `ResidualProcesses.GaussianPolar.comap_subtype_with_density`
- `ResidualProcesses.GaussianPolar.gaussian_polar_joint`
- `ResidualProcesses.GaussianPolar.gaussian_polar_normalized`
- `ResidualProcesses.GaussianPolar.gaussian_direction_radius_independent`
- `ResidualProcesses.GaussianPolar.gaussian_direction_uniform`

### GaussianConditioning.lean

- `ResidualProcesses.GaussianConditioning.radius_direction_measurable`
- `ResidualProcesses.GaussianConditioning.radius_direction_joint`
- `ResidualProcesses.GaussianConditioning.nonzero_version_measurable`
- `ResidualProcesses.GaussianConditioning.nonzero_version_coe`
- `ResidualProcesses.GaussianConditioning.punctured_coe_law`
- `ResidualProcesses.GaussianConditioning.nonzero_version_law`
- `ResidualProcesses.GaussianConditioning.summary_radius_direction_joint`
- `ResidualProcesses.GaussianConditioning.parameter_conditional`
- `ResidualProcesses.GaussianConditioning.gaussian_summary_conditional`
- `ResidualProcesses.GaussianConditioning.original_sample_conditional`
- `ResidualProcesses.GaussianConditioning.original_summary_polar_joint`
- `ResidualProcesses.GaussianConditioning.original_coarsened_joint`
- `ResidualProcesses.GaussianConditioning.original_coarsened_conditional`

### LikelihoodSummaries.lean

- `ResidualProcesses.LikelihoodSummaries.summary_measurable`
- `ResidualProcesses.LikelihoodSummaries.gls_annihilates_noise`
- `ResidualProcesses.LikelihoodSummaries.gls_uses_summary`
- `ResidualProcesses.LikelihoodSummaries.profiled_quadratic_summary`
- `ResidualProcesses.LikelihoodSummaries.ml_objective_summary`
- `ResidualProcesses.LikelihoodSummaries.reml_objective_summary`
- `ResidualProcesses.LikelihoodSummaries.selected_fit_measurable`

### GaussianSubspaces.lean

- `ResidualProcesses.GaussianSubspaces.independent_regroup`
- `ResidualProcesses.GaussianSubspaces.orthonormal_coordinates_law`
- `ResidualProcesses.GaussianSubspaces.orthogonal_coordinates_independent`
- `ResidualProcesses.GaussianSubspaces.structured_response_independent`
- `ResidualProcesses.GaussianSubspaces.noise_basis_orthonormal`
- `ResidualProcesses.GaussianSubspaces.noise_basis_spans`
- `ResidualProcesses.GaussianSubspaces.structured_noise_basis_orthogonal`
- `ResidualProcesses.GaussianSubspaces.coordinates_measurable`
- `ResidualProcesses.GaussianSubspaces.coordinates_law`
- `ResidualProcesses.GaussianSubspaces.mixed_model_coordinates_independent`
- `ResidualProcesses.GaussianSubspaces.mixed_model_summary_coordinates_joint`
- `ResidualProcesses.GaussianSubspaces.mixed_model_noise_reconstruction`


### Actual conditional primary marks

`ResidualProcesses.ProjectedConditional.actual_projected_conditional_kernel`
now assembles the conditional primary-mark law on the original mixed-model
probability space. The fixed design may be arbitrary, provided the combined
pure-error space has positive dimension. Its kernel depends only on the
observed structured response, observed residual energy and a measurable
summary-based fitted scale. It is derived from independent standard-Gaussian
observation noise and arbitrary independent random effects, with no moments
on the latter; it assumes neither independence from the structured response
nor a conditional spherical law. The residual basis is constructed. The zero
coordinate event is proved null, and its chosen measurable version cannot
change the sampling law. The theorem concerns the combined projection R;
identification with each retained diagnostic, actual fitted-ordering
measurability, the complete secondary law and calibration remain separately
mapped obligations. This is not full verification of either entire manuscript
proposition or of a calibration theorem.

### ProjectedConditional.lean

- `ResidualProcesses.ProjectedConditional.basis_energy`
- `ResidualProcesses.ProjectedConditional.observed_energy`
- `ResidualProcesses.ProjectedConditional.spherical_marks_measurable`
- `ResidualProcesses.ProjectedConditional.marks_reconstruction`
- `ResidualProcesses.ProjectedConditional.actual_projected_conditional_kernel`


### Fitted ordering assembly and finite Gaussian statistic continuity

`prop:projected-sufficiency` and `prop:general-conditional`: the actual full
and partial GLS/BLUP orderings now factor through the observed likelihood
summary, with measurability derived for measurable covariance-selection
rules. This closes the fitted-ordering obligation mentioned in the earlier
milestone above. It does not prove existence of a measurable optimizer.

- `ResidualProcesses.LikelihoodSummaries.partial_ordering_annihilates_noise`
- `ResidualProcesses.LikelihoodSummaries.partial_ordering_uses_summary`
- `ResidualProcesses.LikelihoodSummaries.partial_ordering_formula`
- `ResidualProcesses.LikelihoodSummaries.matrix_add_measurable`
- `ResidualProcesses.LikelihoodSummaries.matrix_sub_measurable`
- `ResidualProcesses.LikelihoodSummaries.fitted_ordering_summary_measurable`
- `ResidualProcesses.LikelihoodSummaries.actual_fitted_ordering_summary`

`prop:conditional-size-bound`: GaussianSeminorm derives atomlessness and
cdf continuity of actual finite Gaussian KS and root-CvM statistics from a
nonzero matrix entry, allowing singular covariance. Positive homogeneity
and the previously proved Gaussian polar law establish absence of nonzero
atoms; a derived nondegenerate Gaussian coordinate excludes an atom at zero.
This closes the finite-reference continuity ingredient only. It does not
establish uniform anti-concentration over growing or changing grids
(`lem:projected-anticoncentration`), nor either full calibration theorem.

- `ResidualProcesses.GaussianSeminorm.homogeneous_no_nonzero_atoms`
- `ResidualProcesses.GaussianSeminorm.linear_zero_null`
- `ResidualProcesses.GaussianSeminorm.homogeneous_atomless`
- `ResidualProcesses.GaussianSeminorm.linear_map_norm_atomless`
- `ResidualProcesses.GaussianSeminorm.matrix_ks_atomless`
- `ResidualProcesses.GaussianSeminorm.matrix_cvm_atomless`
- `ResidualProcesses.GaussianSeminorm.atomless_cdf_continuous`


### Actual F/O conditional-law assembly

`prop:general-conditional`: ConditionalDiagnosticAssembly now derives both
original-sample conditional kernels and their observable Gaussian simulation
formulas from independent Gaussian observation noise, arbitrary independent
random effects, and independent fresh Gaussian draws. It constructs the
combined projection and its residual basis. Fitted covariance and scale are
measurable functions of the likelihood summary, as specified by the paper's
selection policy. The GLS/BLUP ordering measurability and ML/contrast-REML
objective dependence are proved in LikelihoodSummaries. The assembly does
not assume a conditional representation or Gaussian orthogonal independence.
The fitted F and O matrices and their extra positive-contraction covariances
are derived; secondary_refit_identity connects them to actual GLS-refitted
pseudo-outcomes. SphericalDiagnosticDraw identifies the conditional primary
kernel with the exact fresh ambient-Gaussian formula (CR), proving its zero
normalization event null. A single common draw preserves the joint law.

`prop:projected-sufficiency`: contained_projection, contained_O_marks and
contained_O_secondary identify the actual O marks and secondary matrix under
an explicit containment witness X=ZH. Together with the summary and Gaussian
assemblies above this closes the exact contained-design mark-law obligation.
Measurable relative-scale functions are compositions of the proved ordering
maps; their specific quantile constructions are separately mapped.

These exact laws do not prove uniform anti-concentration, asymptotic radial
replacement, fixed/growing-B calibration, grid nondegeneracy or covariance-rate
conditions. The separate structured-whitener extension is not claimed as a
formal audit of the Julia Cholesky implementation. Those qualifications
supersede the older milestones that listed all F/O mark assemblies as open.

### DiagnosticDecomposition.lean

- `ResidualProcesses.DiagnosticDecomposition.sqrt_fixes`
- `ResidualProcesses.DiagnosticDecomposition.sqrt_fixes_combined`
- `ResidualProcesses.DiagnosticDecomposition.whitening_fixes_combined`
- `ResidualProcesses.DiagnosticDecomposition.projection_fixes_combined`
- `ResidualProcesses.DiagnosticDecomposition.diagnostics_preserve_combined`
- `ResidualProcesses.DiagnosticDecomposition.contained_projection`
- `ResidualProcesses.DiagnosticDecomposition.contained_O_identity`
- `ResidualProcesses.DiagnosticDecomposition.primary_decomposition`

### GeneralConditionalMarks.lean

- `ResidualProcesses.GeneralConditionalMarks.conditional_parameter_transform`
- `ResidualProcesses.GeneralConditionalMarks.offset_transform_measurable`
- `ResidualProcesses.GeneralConditionalMarks.diagnostic_kernel_spherical`
- `ResidualProcesses.GeneralConditionalMarks.actual_diagnostic_conditional_kernel`
- `ResidualProcesses.GeneralConditionalMarks.fitted_diagnostics_measurable`
- `ResidualProcesses.GeneralConditionalMarks.actual_FO_conditional_kernel`

### DiagnosticCovariance.lean

- `ResidualProcesses.DiagnosticCovariance.orthogonal_projection_nonneg`
- `ResidualProcesses.DiagnosticCovariance.orthogonal_projection_le_one`
- `ResidualProcesses.DiagnosticCovariance.residual_covariance_formula`
- `ResidualProcesses.DiagnosticCovariance.transformed_covariance_formula`
- `ResidualProcesses.DiagnosticCovariance.transformed_covariance_le`
- `ResidualProcesses.DiagnosticCovariance.secondary_gram`
- `ResidualProcesses.DiagnosticCovariance.F_covariance`
- `ResidualProcesses.DiagnosticCovariance.O_covariance`
- `ResidualProcesses.DiagnosticCovariance.secondary_covariances_le_one`
- `ResidualProcesses.DiagnosticCovariance.secondary_preserves_combined`
- `ResidualProcesses.DiagnosticCovariance.extra_covariance`
- `ResidualProcesses.DiagnosticCovariance.residual_apply`
- `ResidualProcesses.DiagnosticCovariance.secondary_refit_identity`

### GeneralWhitenerGram.lean

- `ResidualProcesses.GeneralWhitenerGram.whitener_transpose_mul`
- `ResidualProcesses.GeneralWhitenerGram.whitener_transpose_fixes`
- `ResidualProcesses.GeneralWhitenerGram.general_whitener_secondary`

### SecondaryDiagnosticLaw.lean

- `ResidualProcesses.SecondaryDiagnosticLaw.orthogonal_noise_independent`
- `ResidualProcesses.SecondaryDiagnosticLaw.independent_subspace_replacement`
- `ResidualProcesses.SecondaryDiagnosticLaw.extra_annihilates_noise`
- `ResidualProcesses.SecondaryDiagnosticLaw.extra_uses_structured`
- `ResidualProcesses.SecondaryDiagnosticLaw.joint_secondary_law`
- `ResidualProcesses.SecondaryDiagnosticLaw.secondary_map_measurable`
- `ResidualProcesses.SecondaryDiagnosticLaw.actual_secondary_conditional_kernel`
- `ResidualProcesses.SecondaryDiagnosticLaw.secondary_kernel_split`
- `ResidualProcesses.SecondaryDiagnosticLaw.fitted_secondary_measurable`
- `ResidualProcesses.SecondaryDiagnosticLaw.actual_FO_secondary_split`

### SphericalDiagnosticDraw.lean

- `ResidualProcesses.SphericalDiagnosticDraw.coordinate_projection_norm`
- `ResidualProcesses.SphericalDiagnosticDraw.direction_draw_measurable`
- `ResidualProcesses.SphericalDiagnosticDraw.direction_draw_law`
- `ResidualProcesses.SphericalDiagnosticDraw.coordinate_nonzero_ae`
- `ResidualProcesses.SphericalDiagnosticDraw.spherical_mark_gaussian_identity`
- `ResidualProcesses.SphericalDiagnosticDraw.mark_kernel_gaussian`
- `ResidualProcesses.SphericalDiagnosticDraw.diagnostic_kernel_gaussian`

### ConditionalDiagnosticAssembly.lean

- `ResidualProcesses.ConditionalDiagnosticAssembly.general_conditional_representation`
- `ResidualProcesses.ConditionalDiagnosticAssembly.contained_O_marks`
- `ResidualProcesses.ConditionalDiagnosticAssembly.contained_O_secondary`


### Actual finite-reference rank calibration

`thm:projected-calibration`, `thm:general-grid-calibration` (finite-reference
component only): FiniteRankCalibration derives row exchangeability from the
iid product law, no marginal ties from the atomless statistic laws, and the
exact conservative and two-sided rank bounds. The scale score is the actual
minimum of marginal upper ranks across smoothing scales of one test. Its
measurability, permutation equivariance and maximum tie multiplicity are
proved. The ordinary single-column rank is exactly uniform; plus_one_count
identifies it with the implemented plus-one count. GaussianRankCalibration
applies the result to actual matrix KS/root-CvM statistics, deriving the
atomlessness assumptions from nonzero Gaussian matrix coordinates. Singular
covariance and dependence between scale columns are allowed.

These results are for the iid reference array. They do not assume, or prove,
that replacing its first row by the actual fitted primary statistic is
asymptotically harmless. Uniform anti-concentration, radial replacement and
the complete fixed/growing-B theorem assemblies remain open. The conservative
bound allowing arbitrary ties is also an ingredient of `prop:projected-sphere`;
its entire original-sample conditional-rank assembly is separately required.

### FiniteRankCalibration.lean

- `ResidualProcesses.FiniteRankCalibration.iid_exchangeable`
- `ResidualProcesses.FiniteRankCalibration.iid_score_exchangeable`
- `ResidualProcesses.FiniteRankCalibration.iid_rank_conservative`
- `ResidualProcesses.FiniteRankCalibration.rank_strict`
- `ResidualProcesses.FiniteRankCalibration.rank_injective`
- `ResidualProcesses.FiniteRankCalibration.scale_score_equivariant`
- `ResidualProcesses.FiniteRankCalibration.scale_score_measurable`
- `ResidualProcesses.FiniteRankCalibration.scale_score_ties`
- `ResidualProcesses.FiniteRankCalibration.diagonal_null`
- `ResidualProcesses.FiniteRankCalibration.iid_statistic_injective`
- `ResidualProcesses.FiniteRankCalibration.measurable_tie_size`
- `ResidualProcesses.FiniteRankCalibration.tie_bound_iff`
- `ResidualProcesses.FiniteRankCalibration.measurableSet_tie_bound`
- `ResidualProcesses.FiniteRankCalibration.iid_scale_rank_bounds`
- `ResidualProcesses.FiniteRankCalibration.iid_scale_rank_conservative`
- `ResidualProcesses.FiniteRankCalibration.rank_le_iff`
- `ResidualProcesses.FiniteRankCalibration.rank_of_rank`
- `ResidualProcesses.FiniteRankCalibration.iid_single_rank_exact`
- `ResidualProcesses.FiniteRankCalibration.plus_one_count`

### GaussianRankCalibration.lean



### Actual observed-grid and implemented-quantile nondegeneracy

`lem:cell-grid-nondegeneracy`: complete deterministic assembly in
ObservedGridNondegeneracy.smoothed_grid_nondegeneracy and
indicator_grid_nondegeneracy. The raw repeated-observation contrast is
orthogonal to every actual affine design column; projection identities,
contrast norms, quintic strictness, sign/tie handling, explicit ceiling bin
construction, heavy-bin existence and weighted observed-grid counting are
all derived. The integrated constant is 108 (stronger than the previous
written 216). Indicators have the stronger unit-gap bound. No assumed
variance lower bound or limiting ordering distribution is a premise.

`cor:random-slope-grid`, `cor:level-grid` (range component only):
CellIntervalMass proves the short-interval observation-mass bound.
EmpiricalOrderQuantile formalizes the actual ceiling order-statistic
convention from numerical/GOFLMM/src/processes.jl, using the sorted
permutation of all observations. It proves that the closed central interval
contains more than 90% of the observations, including ties. QuantileEnergy
bounds its squared width by 80 times the observation second moment.
ObservedQuantileRange connects these to actual repeated-cell observations,
proves that the implementation's fallback is inactive on the good-cell
event, and derives a positive lower bound on relative smoothing scales.
These are finite deterministic results. The final triangular sampling and
calibration assemblies are still required; the corollaries as a whole are
not marked fully verified.

### GridContrasts.lean

- `ResidualProcesses.GridContrasts.contrast_dot`
- `ResidualProcesses.GridContrasts.contrast_affine_zero`
- `ResidualProcesses.GridContrasts.contrast_norm`
- `ResidualProcesses.GridContrasts.contrast_design_orthogonal`
- `ResidualProcesses.GridContrasts.projection_fixes_contrast`
- `ResidualProcesses.GridContrasts.contrast_score_projection`
- `ResidualProcesses.GridContrasts.contrast_energy_bound`
- `ResidualProcesses.GridContrasts.projected_grid_variance_bound`
- `ResidualProcesses.GridContrasts.selected_cell_variance_bound`

### SmoothedGridContrasts.lean

- `ResidualProcesses.SmoothedGridContrasts.base_lt_one`
- `ResidualProcesses.SmoothedGridContrasts.positive_gap`
- `ResidualProcesses.SmoothedGridContrasts.sigma_one_of_nonpos`
- `ResidualProcesses.SmoothedGridContrasts.triple_contrast_identity`
- `ResidualProcesses.SmoothedGridContrasts.uniform_triple_gap`
- `ResidualProcesses.SmoothedGridContrasts.smoothed_score_formula`
- `ResidualProcesses.SmoothedGridContrasts.smoothed_cell_gap`
- `ResidualProcesses.SmoothedGridContrasts.indicator_triple_contrast`
- `ResidualProcesses.SmoothedGridContrasts.indicator_cell_gap`
- `ResidualProcesses.SmoothedGridContrasts.smoothed_selected_variance`
- `ResidualProcesses.SmoothedGridContrasts.indicator_selected_variance`

### WeightedGridMass.lean

- `ResidualProcesses.WeightedGridMass.weighted_prefix_mass`
- `ResidualProcesses.WeightedGridMass.weighted_variance_lower`
- `ResidualProcesses.WeightedGridMass.exists_variance_lower`

### FiniteIntervalBins.lean

- `ResidualProcesses.FiniteIntervalBins.bin_bounds`
- `ResidualProcesses.FiniteIntervalBins.same_bin_distance`
- `ResidualProcesses.FiniteIntervalBins.exists_heavy_bin`
- `ResidualProcesses.FiniteIntervalBins.grid_bins_pos`
- `ResidualProcesses.FiniteIntervalBins.grid_bins_cover`
- `ResidualProcesses.FiniteIntervalBins.bounded_same_bin`

### ObservedGridNondegeneracy.lean

- `ResidualProcesses.ObservedGridNondegeneracy.midpoint_average_lower`
- `ResidualProcesses.ObservedGridNondegeneracy.grid_bounds_from_contrasts`
- `ResidualProcesses.ObservedGridNondegeneracy.variance_nonneg`
- `ResidualProcesses.ObservedGridNondegeneracy.smoothed_grid_nondegeneracy`
- `ResidualProcesses.ObservedGridNondegeneracy.indicator_grid_nondegeneracy`

### CellIntervalMass.lean

- `ResidualProcesses.CellIntervalMass.profile_separation`
- `ResidualProcesses.CellIntervalMass.cell_separation`
- `ResidualProcesses.CellIntervalMass.one_profile_in_short_interval`
- `ResidualProcesses.CellIntervalMass.short_interval_mass`
- `ResidualProcesses.CellIntervalMass.central_interval_positive`

### EmpiricalOrderQuantile.lean

- `ResidualProcesses.EmpiricalOrderQuantile.index_bounds`
- `ResidualProcesses.EmpiricalOrderQuantile.index_mono`
- `ResidualProcesses.EmpiricalOrderQuantile.quantile_interval_mass`
- `ResidualProcesses.EmpiricalOrderQuantile.central_mass`

### QuantileEnergy.lean

- `ResidualProcesses.QuantileEnergy.order_statistic_energy`
- `ResidualProcesses.QuantileEnergy.quantile_energy`
- `ResidualProcesses.QuantileEnergy.central_range_energy`
- `ResidualProcesses.QuantileEnergy.ordering_interval_of_positive`

### ObservedQuantileRange.lean

- `ResidualProcesses.ObservedQuantileRange.observation_count_pos`
- `ResidualProcesses.ObservedQuantileRange.values_interval_mass`
- `ResidualProcesses.ObservedQuantileRange.values_energy`
- `ResidualProcesses.ObservedQuantileRange.observed_range_bounds`
- `ResidualProcesses.ObservedQuantileRange.relative_scale_lower`


### Stochastic observed-grid localisation

`cor:random-slope-grid`, `cor:level-grid` (nondegeneracy component):
GridLocalisation derives positive lower variance bounds in probability from
slope activity, vanishing weighted slope prediction error and bounded fitted
centre energy, for arbitrary cell counts/weights. Its relative-scale result
also uses bounded fitted observation energy and the actual implemented
ceiling-quantile range; its fixed-scale result allows arbitrary fitted scales
above a positive lower bound. The indicator result includes ties. These
results establish the (PN) component under the explicit prediction inputs.
They still need connection to the complete actual ML/REML coefficient
sampling model and the separate calibration theorem; neither corollary is
marked wholly verified.

### GridLocalisation.lean

- `ResidualProcesses.GridLocalisation.threshold_pos`
- `ResidualProcesses.GridLocalisation.nondegenerate_on_good_cells`
- `ResidualProcesses.GridLocalisation.fixed_scale_grid_in_probability`
- `ResidualProcesses.GridLocalisation.relative_scale_grid_in_probability`
- `ResidualProcesses.GridLocalisation.indicator_grid_in_probability`


### Primitive Gaussian slope laws, including varying partial-target variance

`cor:random-slope-grid`, `cor:level-grid` (Gaussian activity component):
GaussianSlopeLaws derives the marginal cell-slope law from independent
Gaussian coefficient vectors, their actual slope means and variances. The
intercept and slope within each vector may be correlated; singular vectors
are allowed. The partial target's omitted-group means are retained, and its
variance is exactly sum(selected v_l) + sum(omitted v_l/m_l). The full model's
(SA) follows from these primitive laws.

GaussianSmallBalls derives density and Chebyshev bounds from the actual
normal measures. Their combination proves uniform vanishing of small-ball
probabilities over every nonnegative variance when beta is nonzero, or over
variances eventually bounded below. partial_slope_activity establishes (LS)
from the actual coefficient model with fixed or growing group counts. The
positive-liminf variance condition is expressed equivalently as an eventual
positive lower bound. No independence between cells or assumed cell-slope
marginal law is needed by this final theorem. This scalar small-ball result
is separate from the still-open uniform Gaussian-process KS/CvM
anti-concentration theorem.

### GaussianSlopeLaws.lean

- `ResidualProcesses.GaussianSlopeLaws.normal_finite_sum`
- `ResidualProcesses.GaussianSlopeLaws.coefficient_coordinate_law`
- `ResidualProcesses.GaussianSlopeLaws.full_cell_slope_law`
- `ResidualProcesses.GaussianSlopeLaws.weighted_slope_law`
- `ResidualProcesses.GaussianSlopeLaws.partial_target_sum`
- `ResidualProcesses.GaussianSlopeLaws.partial_target_variance`
- `ResidualProcesses.GaussianSlopeLaws.partial_cell_slope_law`
- `ResidualProcesses.GaussianSlopeLaws.full_slope_activity`

### GaussianSmallBalls.lean

- `ResidualProcesses.GaussianSmallBalls.density_bound`
- `ResidualProcesses.GaussianSmallBalls.interval_density_bound`
- `ResidualProcesses.GaussianSmallBalls.variance_lower_bound`
- `ResidualProcesses.GaussianSmallBalls.nonzero_mean_small_variance`
- `ResidualProcesses.GaussianSmallBalls.uniform_smallballs_nonzero_mean`
- `ResidualProcesses.GaussianSmallBalls.uniform_smallballs_positive_variance`
- `ResidualProcesses.GaussianSmallBalls.activity_varying_gaussian`
- `ResidualProcesses.GaussianSmallBalls.partial_slope_activity`

## Actual ML/REML full-ordering grid assemblies

For `cor:random-slope-grid` and the full-ordering part of the three-profile
argument: PredictionEnergy derives stochastic energy bounds from the
centered finite-covariance sampling assumptions and covariance trace bound.
IndexedThreeProfile constructs the exact row reindexing, extracts cell
centres/slopes from the actual GLS+BLUP prediction, and proves the actual
combined-design affine identity, allowing singular fitted random-effect
covariance. Small-ball mass integrability follows from coordinate L2.
MLREMLGridInputs then derives prediction/energy inputs and fixed/relative
grid nondegeneracy directly from the actual approximate global ML or
canonical-contrast REML objective. It assumes (SA) explicitly: Gaussian
coefficient results above establish when (SA) holds, but a final wrapper
identifying those coefficient arrays with the arbitrary affine Z sampling
model is not yet supplied. It does not prove calibration or partial-ordering
component recovery. General GridLocalisation now permits arbitrary finite
column types, including the actual Sum-indexed combined design.

### PredictionEnergy.lean


### IndexedThreeProfile.lean


### MLREMLGridInputs.lean


## Uniform Gaussian KS anti-concentration (coefficient geometry)

For the KS part of `lem:projected-anticoncentration`, GaussianMaxSections
derives Gaussian regression independence and the exact finite maximum law
as a sum of conditional-section integrals. Lexicographic winners cover
singular covariance and perfectly correlated coordinates. Monotonicity of
the sections gives a dimension-independent short-interval bound for bounded
means and unit variances, then for centered coordinates with variances
bounded below. This uses the conditioning idea of Chernozhukov, Chetverikov
and Kato (2015), Lemmas 5--6, with an independently proved, looser compact-
threshold bound and no assumed density or anti-concentration conclusion.

GaussianLowVariance proves uniform removal of small-variance coordinates
and uniform supremum tightness directly from the existing Gaussian chaining
theorem, exact sampling moments and coefficient-distance domination by a
[0,1]-valued coordinate. GaussianAbsoluteMaximum transfers the finite maximum
bound to the actual KS norm by a signed-coordinate construction. Finally,
GaussianUniformKS assembles a fully dimension-uniform KS small-interval bound
from independent standard Gaussian sampling, coefficient norms at most one,
the stated entropy geometry and one norm bounded away from zero. It allows
arbitrarily many zero-variance coordinates. The actual projected-weight instantiation is proved below. The later
root-CvM modules provide its integrated-variance counterpart; the sampling
and calibration connections are tracked separately.

### GaussianMaxSections.lean

- `ResidualProcesses.GaussianMaxSections.winner_exists`
- `ResidualProcesses.GaussianMaxSections.winner_unique`
- `ResidualProcesses.GaussianMaxSections.section_measurable`
- `ResidualProcesses.GaussianMaxSections.section_monotone`
- `ResidualProcesses.GaussianMaxSections.winner_section`
- `ResidualProcesses.GaussianMaxSections.correlation_le_one`
- `ResidualProcesses.GaussianMaxSections.regression_independent`
- `ResidualProcesses.GaussianMaxSections.band_measurable`
- `ResidualProcesses.GaussianMaxSections.band_integral`
- `ResidualProcesses.GaussianMaxSections.winner_band_integral`
- `ResidualProcesses.GaussianMaxSections.maximum_of_winner`
- `ResidualProcesses.GaussianMaxSections.winner_event_measurable`
- `ResidualProcesses.GaussianMaxSections.maximum_band_sum`
- `ResidualProcesses.GaussianMaxSections.maximum_band_integral`
- `ResidualProcesses.GaussianMaxSections.upper_density_pos`
- `ResidualProcesses.GaussianMaxSections.lower_density_pos`
- `ResidualProcesses.GaussianMaxSections.density_upper`
- `ResidualProcesses.GaussianMaxSections.density_lower`
- `ResidualProcesses.GaussianMaxSections.section_mass_monotone`
- `ResidualProcesses.GaussianMaxSections.section_density_integrable`
- `ResidualProcesses.GaussianMaxSections.bounded_means_band_bound`
- `ResidualProcesses.GaussianMaxSections.coordinate_le_maximum`
- `ResidualProcesses.GaussianMaxSections.maximum_le`
- `ResidualProcesses.GaussianMaxSections.normalized_band_inclusion`
- `ResidualProcesses.GaussianMaxSections.positive_variance_band_bound`

### GaussianLowVariance.lean

- `ResidualProcesses.GaussianLowVariance.linear_moments`
- `ResidualProcesses.GaussianLowVariance.uniform_small_coefficients`
- `ResidualProcesses.GaussianLowVariance.uniform_low_variance_coordinates`
- `ResidualProcesses.GaussianLowVariance.uniform_supremum_tight`

### GaussianAbsoluteMaximum.lean

- `ResidualProcesses.GaussianAbsoluteMaximum.signed_eval`
- `ResidualProcesses.GaussianAbsoluteMaximum.signed_maximum_eq_norm`
- `ResidualProcesses.GaussianAbsoluteMaximum.signed_map_apply`
- `ResidualProcesses.GaussianAbsoluteMaximum.positive_variance_absolute_bound`

### GaussianUniformKS.lean

- `ResidualProcesses.GaussianUniformKS.linear_vector_gaussian`
- `ResidualProcesses.GaussianUniformKS.linear_vector_measurable`
- `ResidualProcesses.GaussianUniformKS.norm_restrict_eq`
- `ResidualProcesses.GaussianUniformKS.small_norm_bound`
- `ResidualProcesses.GaussianUniformKS.uniform_ks_anticoncentration`

## Actual projected-weight KS instantiation

MonotoneWeightGeometry proves the normalized coefficient norm/variance
identities for actual residual projections and the required entropy bound
from bounded nested finite weight vectors. It assembles the actual projected
Gaussian KS statistic with a maximum-variance lower bound, so geometric and
distributional conclusions are not premises. Separate concrete lemmas verify
the weight hypotheses for every positive quintic scale and closed indicators,
including ties and arbitrary finite grids. This is the deterministic-grid KS
part of `lem:projected-anticoncentration`; uniform root-CvM and conditional
random-grid/localisation assemblies remain separate obligations.

### MonotoneWeightGeometry.lean

- `ResidualProcesses.MonotoneWeightGeometry.coefficient_sub`
- `ResidualProcesses.MonotoneWeightGeometry.coefficient_norm_sq`
- `ResidualProcesses.MonotoneWeightGeometry.coefficient_contraction`
- `ResidualProcesses.MonotoneWeightGeometry.mean_bounds`
- `ResidualProcesses.MonotoneWeightGeometry.coefficient_norm_bound`
- `ResidualProcesses.MonotoneWeightGeometry.ordered_metric_domination`
- `ResidualProcesses.MonotoneWeightGeometry.metric_domination`
- `ResidualProcesses.MonotoneWeightGeometry.projected_variance`
- `ResidualProcesses.MonotoneWeightGeometry.projected_linear_process`
- `ResidualProcesses.MonotoneWeightGeometry.uniform_projected_ks`
- `ResidualProcesses.MonotoneWeightGeometry.quintic_weights`
- `ResidualProcesses.MonotoneWeightGeometry.indicator_weights`

## Uniform Gaussian root-CvM anti-concentration

For the root-CvM part of `lem:projected-anticoncentration`, the new modules
prove a finite-dimensional route independent of the manuscript compactness
argument. GaussianSquareIntervals controls an arbitrary positive scalar
quadratic of a normal variable uniformly in its linear and constant terms.
GaussianEnergyDirection uses the actual entropy geometry and integrated
variance to derive a unit direction with quadratic coefficient at least
v^4/(32*bins(v)); no leading-eigenvalue lower bound is assumed.
GaussianDirectionSplit derives the standard normal direction law and its
independence from the residual vector. GaussianQuadraticConditioning uses
Fubini, and GaussianEnergyIntervals applies the resulting interval bound to
the actual weighted Gaussian energy. GaussianUniformCvM combines this with
derived uniform tightness to prove uniform root-CvM anti-concentration.
GaussianProjectedAntiConcentration instantiates the residual projection,
bounded nested weights and exact equal-weight observed grid, including ties.
All dimension, grid-size and rank variation is allowed by the explicit
finite hypotheses. Gaussian inputs are actual iid sampling laws, not assumed
anti-concentration, conditional-quadratic or spectral conclusions.

### GaussianSquareIntervals.lean

- `ResidualProcesses.GaussianSquareIntervals.normal_interval`
- `ResidualProcesses.GaussianSquareIntervals.squared_interval`
- `ResidualProcesses.GaussianSquareIntervals.quadratic_interval`
- `ResidualProcesses.GaussianSquareIntervals.quadratic_lower_bound`

### GaussianEnergyDirection.lean

- `ResidualProcesses.GaussianEnergyDirection.active_mass`
- `ResidualProcesses.GaussianEnergyDirection.bins_pos`
- `ResidualProcesses.GaussianEnergyDirection.bins_cover`
- `ResidualProcesses.GaussianEnergyDirection.nondegenerate_direction`

### GaussianDirectionSplit.lean

- `ResidualProcesses.GaussianDirectionSplit.coordinate_measurable`
- `ResidualProcesses.GaussianDirectionSplit.residual_measurable`
- `ResidualProcesses.GaussianDirectionSplit.coordinate_law`
- `ResidualProcesses.GaussianDirectionSplit.coordinate_covariance`
- `ResidualProcesses.GaussianDirectionSplit.direction_independent`
- `ResidualProcesses.GaussianDirectionSplit.direction_joint_law`
- `ResidualProcesses.GaussianDirectionSplit.process_decomposition`

### GaussianQuadraticConditioning.lean

- `ResidualProcesses.GaussianQuadraticConditioning.product_quadratic_interval`

### GaussianEnergyIntervals.lean

- `ResidualProcesses.GaussianEnergyIntervals.energy_measurable`
- `ResidualProcesses.GaussianEnergyIntervals.linearTerm_measurable`
- `ResidualProcesses.GaussianEnergyIntervals.energy_decomposition`
- `ResidualProcesses.GaussianEnergyIntervals.energy_interval`
- `ResidualProcesses.GaussianEnergyIntervals.geometric_energy_interval`

### GaussianUniformCvM.lean

- `ResidualProcesses.GaussianUniformCvM.energy_nonneg`
- `ResidualProcesses.GaussianUniformCvM.root_energy_le_norm`
- `ResidualProcesses.GaussianUniformCvM.root_band_subset`
- `ResidualProcesses.GaussianUniformCvM.uniform_cvm_anticoncentration`

### GaussianProjectedAntiConcentration.lean

- `ResidualProcesses.GaussianProjectedAntiConcentration.uniform_projected_cvm`
- `ResidualProcesses.GaussianProjectedAntiConcentration.uniform_observed_cvm`

## Conditional statistic kernel and random-grid localisation

ProjectedStatisticKernel constructs the measurable KS/root-CvM transformation
of the actual projected-Gaussian mark kernel and identifies it with the
observable Gaussian simulation formula. Uniform kernel anti-concentration
follows from the proved deterministic bounds. Its random-grid theorem
localises on matching observable variance nondegeneracy in outer probability,
allowing changing dimension and design. The (PN) premise is explicit; final
connection to the primitive ML/REML grid corollaries, fitted-primary coupling
and rank calibration is still required. This is not the full calibration
theorem.

### ProjectedStatisticKernel.lean

- `ResidualProcesses.ProjectedStatisticKernel.statistic_measurable`
- `ResidualProcesses.ProjectedStatisticKernel.fixed_statistic_measurable`
- `ResidualProcesses.ProjectedStatisticKernel.statistic_kernel_apply`
- `ResidualProcesses.ProjectedStatisticKernel.uniform_kernel_bound`
- `ResidualProcesses.ProjectedStatisticKernel.random_grid_localisation`

## Actual fitted-grid continuity and statistic replacement ingredients

ProjectionReindex proves exact transport of the constructed residual matrix
and its quadratic variance under an observation permutation, including
singular designs. ObservedStatisticKernel connects the actual cell-grid
nondegeneracy theorem to both matching statistic-kernel variance conditions.
FittedGridMeasurability derives measurability from the actual fitted
parameters, observations, GLS inverse and BLUP formula; the reindexed
combined design is exactly [Z,X]. MLREMLKernelContinuity now assembles full
fitted-grid kernel anti-concentration from primitive approximate-global
ML/REML sampling hypotheses, explicit (SA), and measurable selection.
Noise/prediction consistency and (PN) are derived, not premises.

QuantileMeasurability proves measurability of the actual ceiling order
statistic, central range and full-range fallback even at ties.
RelativeObservedKernel includes the implementation's indicator branch at
zero range. MLREMLRelativeKernelContinuity assembles the same primitive
ML/REML result for this actual relative rule, with no separately assumed
quantile consistency or (PN). These are conditional Gaussian-reference
continuity assemblies, not the fitted-primary replacement or rank theorem.

StatisticReplacement proves explicit cdf/comparison-change bounds from a
coupling error and reference small-interval probability, and integrates a
uniform reference bound against an independent random centre. The actual
primary radial coupling and fixed/growing-bootstrap assemblies remain open.

### StatisticReplacement.lean

- `ResidualProcesses.StatisticReplacement.cdf_coupling_bound`
- `ResidualProcesses.StatisticReplacement.changed_comparison_subset`
- `ResidualProcesses.StatisticReplacement.independent_band_bound`
- `ResidualProcesses.StatisticReplacement.independent_comparison_bound`

### ProjectionReindex.lean


### ObservedStatisticKernel.lean


### FittedGridMeasurability.lean


### MLREMLKernelContinuity.lean


### QuantileMeasurability.lean

- `ResidualProcesses.QuantileMeasurability.sorted_value_measurable`
- `ResidualProcesses.QuantileMeasurability.quantile_measurable`
- `ResidualProcesses.QuantileMeasurability.ordering_interval_measurable`
- `ResidualProcesses.QuantileMeasurability.observed_interval_measurable`

### RelativeObservedKernel.lean


### MLREMLRelativeKernelContinuity.lean


## Actual radial and conditional cdf replacement

GaussianRadialEnergy derives full and projected Gaussian energy concentration
from coordinate moments and projection rank. GaussianRadialCoupling combines
these finite bounds with the proved monotone-weight process tightness; the
Gaussian radius and process share the same draw. ProjectedRadialFactor derives
the observed factor from actual sampling and proved noise consistency.
RadialKernelLocalisation and ProjectedRadialProcess give conditional process
replacement in outer probability, with changing dimensions. The latter
identifies the exact observable radial formula; MLREMLRadialReplacement
discharges noise consistency from the actual approximate-global ML/REML
objectives in the retained three-profile regime.

FiniteGridStatistics proves the exact KS/root-CvM functionals and their common
sup-norm perturbation bound. ConditionalStatisticReplacement derives uniform
conditional cdf approximation from coupling error and reference interval
bounds. ProjectedRadialStatistic applies it to the actual radial process.
MLREMLRadialCDF assembles fixed and implemented relative full-fitted-grid cdf
replacement from primitive likelihood/sampling and explicit (SA), with no
assumed consistency, (PN), anti-concentration or coupling remainder.

ProjectedPrimaryStatistic separately proves the original-sample conditional
statistic law for explicit measurable functions of the likelihood summary,
and its exact identity with the radial Gaussian draw. Connecting the actual
fitted grid/selection rule to that summary parameterisation remains necessary
in the final original-sample ML/REML calibration assembly. These cdf results
must not be described as a complete original-sample rank theorem.

RankThreshold proves the plus-one count/order-statistic identity including
ties. ThresholdIntegration controls independent random-cutoff rejection by
uniform cdf error, with no factor growing with bootstrap size. Rank calibration
assemblies are still being completed.

### GaussianRadialEnergy.lean

- `ResidualProcesses.GaussianRadialEnergy.normal_energy_tail`
- `ResidualProcesses.GaussianRadialEnergy.structured_energy_tail`
- `ResidualProcesses.GaussianRadialEnergy.residual_energy_tail`
- `ResidualProcesses.GaussianRadialEnergy.sqrt_unit_gap`

### GaussianRadialCoupling.lean

- `ResidualProcesses.GaussianRadialCoupling.radial_ratio_gap`
- `ResidualProcesses.GaussianRadialCoupling.uniform_radial_process_bound`

### ProjectedRadialFactor.lean

- `ResidualProcesses.ProjectedRadialFactor.response_energy_converges`
- `ResidualProcesses.ProjectedRadialFactor.radial_factor_converges`
- `ResidualProcesses.ProjectedRadialFactor.radial_factor_identity`

### RadialKernelLocalisation.lean

- `ResidualProcesses.RadialKernelLocalisation.conditional_radial_replacement`

### ProjectedRadialProcess.lean

- `ResidualProcesses.ProjectedRadialProcess.radial_draw_formula`
- `ResidualProcesses.ProjectedRadialProcess.projected_radial_replacement`

### MLREMLRadialReplacement.lean


### FiniteGridStatistics.lean

- `ResidualProcesses.FiniteGridStatistics.cvm_eq_norm`
- `ResidualProcesses.FiniteGridStatistics.statistic_measurable`
- `ResidualProcesses.FiniteGridStatistics.cvm_le_sup`
- `ResidualProcesses.FiniteGridStatistics.statistic_lipschitz`
- `ResidualProcesses.FiniteGridStatistics.projected_statistic_identity`
- `ResidualProcesses.FiniteGridStatistics.statistic_error_subset`

### ConditionalStatisticReplacement.lean

- `ResidualProcesses.ConditionalStatisticReplacement.uniform_cdf_replacement`

### ProjectedRadialStatistic.lean

- `ResidualProcesses.ProjectedRadialStatistic.gaussian_statistic_law`
- `ResidualProcesses.ProjectedRadialStatistic.projected_radial_cdf_replacement`

### MLREMLRadialCDF.lean


### ProjectedPrimaryStatistic.lean

- `ResidualProcesses.ProjectedPrimaryStatistic.actual_primary_statistic_kernel`
- `ResidualProcesses.ProjectedPrimaryStatistic.primary_kernel_radial`

### RankThreshold.lean

- `ResidualProcesses.RankThreshold.count_cutoff`

### ThresholdIntegration.lean

- `ResidualProcesses.ThresholdIntegration.threshold_probability`
- `ResidualProcesses.ThresholdIntegration.threshold_replacement_bound`

## Single-column rank transfer with fixed or changing B

ProjectedKernelAtoms derives atomlessness from the actual kernel variance
condition and proves that (PN) makes the exceptional kernels negligible.
SingleRankReplacement identifies the implemented plus-one rejection as a
strict order-statistic comparison, proves its exact iid reference probability,
and derives a rejection-error bound by the primary/reference cdf distance.
The bound is uniform in B, retains primary atoms and all reference ties in
the cutoff identity, and requires atomlessness only for exact reference rank
uniformity. Its conditional assembly allows changing reference laws and
bootstrap counts, with explicit vanishing exceptional-kernel probability.
The conditional limit theorem additionally states the limit of k/(B+1).
Original-sample ML/REML calibration, the rounding step, unconditional transfer
and within-test smoothing-scale selection still require final assemblies.

### ProjectedKernelAtoms.lean

- `ResidualProcesses.ProjectedKernelAtoms.kernel_atomless`
- `ResidualProcesses.ProjectedKernelAtoms.atom_exception_vanishes`

### SingleRankReplacement.lean

- `ResidualProcesses.SingleRankReplacement.rejection_eq_cutoff`
- `ResidualProcesses.SingleRankReplacement.rejection_measurable`
- `ResidualProcesses.SingleRankReplacement.reference_exact`
- `ResidualProcesses.SingleRankReplacement.rank_replacement_bound`
- `ResidualProcesses.SingleRankReplacement.conditional_rank_approximation`
- `ResidualProcesses.SingleRankReplacement.conditional_rank_limit`

## Original-sample full ML/REML single-column calibration

FittedGridSummary identifies the full GLS/BLUP prediction with the actual
summary-based partial-ordering matrix (using the full covariance component).
Both fixed and relative observed-grid arrays, including all ties, are exactly
measurable functions of the observed likelihood summary. RankRounding proves
the implemented plus-one/floor event, its zero-cutoff case, the rounding limit,
and fixed/arbitrarily-growing-B conditional calibration.

ProjectedCalibration assembles the original-sample conditional statistic law,
actual radial cdf approximation, vanishing exceptional-atom probability and
single-column rank validity. Noise consistency and (PN) are explicit premises
of this general assembly. MLREMLFullCalibration discharges both from actual
approximate-global ML or canonical contrast REML and the three-profile sampling
model, with explicit (SA), measurable summary selection and positive finite
pure-error dimension. It treats the full fitted grid with a positive scale
bounded below or the implemented relative scale including all fallback
branches. No covariance-fit consistency, limiting kernel, cdf/rank convergence
or anti-concentration conclusion is assumed. These are complete conditional
single-column results in that stated regime, not complete verification of the
broader manuscript theorems: partial orderings, joint scale-selection
calibration, general F/O offsets, and the retained extensions still need
assemblies. The combined projected mark is identified with O under containment
by the separately mapped actual mark/secondary identities.

BoundedConditionalProbability proves bounded conditional-to-unconditional
integration for changing sampling measures. Its measurable rejection-probability
and joint sampling-law connection still needs to be assembled for the actual
bootstrap experiment before claiming the unconditional theorem is complete.

### FittedGridSummary.lean


### RankRounding.lean

- `ResidualProcesses.RankRounding.zero_rejection`
- `ResidualProcesses.RankRounding.pvalue_rejection`
- `ResidualProcesses.RankRounding.rounding_error`
- `ResidualProcesses.RankRounding.rounding_limit`
- `ResidualProcesses.RankRounding.eventually_interior`
- `ResidualProcesses.RankRounding.fixed_rank_calibration`
- `ResidualProcesses.RankRounding.growing_rank_calibration`

### ProjectedCalibration.lean

- `ResidualProcesses.ProjectedCalibration.reference_kernel_comp`
- `ResidualProcesses.ProjectedCalibration.radial_draw_measurable`
- `ResidualProcesses.ProjectedCalibration.actual_projected_calibration`

### BoundedConditionalProbability.lean

- `ResidualProcesses.BoundedConditionalProbability.probability_integrable`
- `ResidualProcesses.BoundedConditionalProbability.mean_error_bound`
- `ResidualProcesses.BoundedConditionalProbability.conditional_to_unconditional`

### MLREMLFullCalibration.lean


## Original joint reference experiment and unconditional single-column limits

IndependentReferenceKernel constructs the measurable iid reference-row kernel,
proves its exact product law, and proves that appending those conditionally
independent rows to the original primary joint law gives the same product
experiment. Actual rejection probabilities are measurable, including zero and
all-reject integer cutoffs. Their unconditional probability is the integral
of the conditional probability; bounded conditional convergence then gives
fixed and arbitrarily growing-B unconditional limits with changing summary
spaces. MLREMLFullCalibration now includes those unconditional conclusions
for both full fitted fixed/relative grids, in addition to the original-sample
conditional kernel and conditional RankValid statement. This closes the
single-column result in its stated three-profile regime; it does not close
within-test scale-selection or the broader general F/O calibration theorem.

### IndependentReferenceKernel.lean

- `ResidualProcesses.IndependentReferenceKernel.rows_apply`
- `ResidualProcesses.IndependentReferenceKernel.original_joint_with_references`
- `ResidualProcesses.IndependentReferenceKernel.experiment_apply`
- `ResidualProcesses.IndependentReferenceKernel.rejection_event_measurable`
- `ResidualProcesses.IndependentReferenceKernel.rejection_probability_measurable`
- `ResidualProcesses.IndependentReferenceKernel.unconditional_rejection`
- `ResidualProcesses.IndependentReferenceKernel.conditional_rank_to_unconditional`
- `ResidualProcesses.IndependentReferenceKernel.rank_valid_unconditional`

## Within-test scale-selection transfer: finite reference ingredients

ScaleRankStability proves that preserving weak comparisons preserves every
marginal rank and the symmetric minimum-rank score, including ties. Its
primary-row replacement event is contained in the union of coordinate errors
and near-reference events. Independent reference integration yields an
explicit finite B-by-J probability bound without column independence.
ScaleRankReference transports the exact iid rank interval to the actual
separate-primary/reference product and gives a finite coupled-primary bound.
ConditionalFiniteUnion supplies finite-sum/union convergence and a common
anti-concentration width from finitely many marginal inputs. These results
concern smoothing scales within one diagnostic/statistic only. They are
components of the remaining joint calibration assembly, not its completion.

### ScaleRankStability.lean

- `ResidualProcesses.ScaleRankStability.score_eq_of_comparisons`
- `ResidualProcesses.ScaleRankStability.array_measurable`
- `ResidualProcesses.ScaleRankStability.comparison_error_subset`
- `ResidualProcesses.ScaleRankStability.rejection_error_subset`
- `ResidualProcesses.ScaleRankStability.rejection_difference_probability`
- `ResidualProcesses.ScaleRankStability.event_difference_bound`

### ScaleRankReference.lean

- `ResidualProcesses.ScaleRankReference.product_reference_bounds`
- `ResidualProcesses.ScaleRankReference.coupled_reference_bounds`

### ConditionalFiniteUnion.lean

- `ResidualProcesses.ConditionalFiniteUnion.conditional_union`
- `ResidualProcesses.ConditionalFiniteUnion.finite_sum`
- `ResidualProcesses.ConditionalFiniteUnion.common_band`

### ConditionalScaleReplacement.lean

The finite-B conditional replacement and rank interval now follow from marginal coupling and anti-concentration, with a vanishing atom exception. This still requires the actual-model vector-kernel assembly.

- `ResidualProcesses.ConditionalScaleReplacement.conditional_rejection_replacement`
- `ResidualProcesses.ConditionalScaleReplacement.conditional_fixed_rank_bounds`

### ScaleRankDistance.lean

A quantitative deterministic perturbation bound controls the normalised rank without requiring all primary/reference comparisons to agree. This is an ingredient for growing-B scale calibration, not an assumed asymptotic conclusion.

- `ResidualProcesses.ScaleRankDistance.count_difference`
- `ResidualProcesses.ScaleRankDistance.inf_difference`
- `ResidualProcesses.ScaleRankDistance.integer_window_count`
- `ResidualProcesses.ScaleRankDistance.scale_score_integer`
- `ResidualProcesses.ScaleRankDistance.rank_distance_integer`
- `ResidualProcesses.ScaleRankDistance.primary_rank`
- `ResidualProcesses.ScaleRankDistance.reference_rank_distance`
- `ResidualProcesses.ScaleRankDistance.primary_rank_distance`
- `ResidualProcesses.ScaleRankDistance.scale_rank_distance`

### ScaleRankProbability.lean

The product sampling law supplies almost-sure distinct marginal values. Integrating the deterministic rank perturbation gives a normalised-rank tail bound with an anti-concentration term independent of B and an explicit 1/(B+1) remainder. No convergence conclusion is assumed.

- `ResidualProcesses.ScaleRankProbability.indicator_count_integral`
- `ResidualProcesses.ScaleRankProbability.product_rows_injective`
- `ResidualProcesses.ScaleRankProbability.rank_probability_bound`

### ScaleRankGrowing.lean

Generic conditional growing-B within-test calibration is now derived from marginal coupling, anti-concentration and a vanishing atom exception. The proof uses a quantitative integer-rank perturbation bound and exact finite-reference calibration, avoiding any empirical-cdf premise or relation between B and n. The actual ML/REML vector-kernel assembly is still separate.

- `ResidualProcesses.ScaleRankGrowing.conditional_rank_replacement`
- `ResidualProcesses.ScaleRankGrowing.reference_cdf_bound`
- `ResidualProcesses.ScaleRankGrowing.cdf_sandwich_bound`
- `ResidualProcesses.ScaleRankGrowing.conditional_growing_calibration`

### ProjectedScaleKernel.lean

The actual conditional primary law is proved jointly across the scale columns, using a common mark and Gaussian direction. Both measurable vector kernels and the exact common radial-draw identity are supplied; no independence between columns is introduced.

- `ResidualProcesses.ProjectedScaleKernel.statistics_measurable`
- `ResidualProcesses.ProjectedScaleKernel.actual_primary_kernel`
- `ResidualProcesses.ProjectedScaleKernel.primary_kernel_radial`
- `ResidualProcesses.ProjectedScaleKernel.reference_measurable`
- `ResidualProcesses.ProjectedScaleKernel.reference_kernel_apply`

### ScaleRankLaw.lean

Exact product pushforward identities transfer both conditional scale-rank results to the statistic laws. This preserves the common draw within each scale vector.

- `ResidualProcesses.ScaleRankLaw.rejection_measurable`
- `ResidualProcesses.ScaleRankLaw.pvalue_measurable`
- `ResidualProcesses.ScaleRankLaw.product_draw_law`
- `ResidualProcesses.ScaleRankLaw.draw_calibration`

### ProjectedScaleCalibration.lean

The actual original joint conditional kernel is assembled with fixed/growing-B calibration across smoothing scales of one statistic. Gaussian radial coupling, anti-concentration and atom exceptions are derived, with noise consistency and per-scale (PN) explicit inputs still to be discharged by ML/REML.


### MLREMLFullScaleCalibration.lean

Actual primitive sampling and approximate-global ML/REML assumptions, explicit (SA), summary-measurable fitting and positive finite pure-error dimension now give conditional scale calibration for full fitted fixed/relative grids. Noise/prediction consistency, per-column (PN), anti-concentration, coupling and rank limits are derived. Both KS and root-CvM use one common Gaussian vector across scales. The actual independent-reference vector experiment also gives unconditional fixed-B tie intervals and growing-B exact levels.


### VectorReferenceKernel.lean

Measurable iid vector rows preserve all dependence across scales; the original joint experiment and integral identity are proved.

- `ResidualProcesses.VectorReferenceKernel.rows_apply`
- `ResidualProcesses.VectorReferenceKernel.original_joint_with_references`
- `ResidualProcesses.VectorReferenceKernel.experiment_apply`
- `ResidualProcesses.VectorReferenceKernel.event_probability_measurable`
- `ResidualProcesses.VectorReferenceKernel.unconditional_event`
- `ResidualProcesses.VectorReferenceKernel.conditional_to_unconditional`

### ConditionalIntervalIntegration.lean

Conditional probability intervals integrate to unconditional asymptotic bounds, including nonvanishing finite-reference tie widths.

- `ResidualProcesses.ConditionalIntervalIntegration.mean_interval_bound`
- `ResidualProcesses.ConditionalIntervalIntegration.conditional_interval`

### ScaleUnconditionalCalibration.lean

The actual joint vector experiment inherits conditional calibration: fixed B retains the tie interval and growing B has the exact asymptotic level.

- `ResidualProcesses.ScaleUnconditionalCalibration.rank_valid_unconditional`

### FactorCoefficientArrays.lean

Concrete independent group covariance blocks, flattened design multiplication, covariance positivity, BLUP coefficient extraction and the actual full fitted mean identity are verified. These are finite identification ingredients for the remaining component-sampling wrappers.


### IndexedFactorDesign.lean

Finite likelihood-column indexing preserves covariance positivity, the complete random mean, block covariance and actual fitted BLUP prediction. No component identity is assumed.


### ThreeProfileFactorArrays.lean

Concrete three-profile factor designs supply their affine columns, actual coefficient means, fitted full means and exact full/centred-partial MSE identities. The actual indexed GLS/BLUP component bound derives all representation and centering inputs. Stability also bounds centred target energy by full-mean energy. Sampling and final partial-grid calibration remain separate.


### ComponentGridInputs.lean

Actual subset means agree with their cell probes; the target slope includes omitted group sample means. Observation MSE and target energy supply slope-error and fitted centre/process energy inputs.


### MLREMLComponentPrediction.lean

Primitive sampling, approximate-global ML/REML objectives, actual selected group covariance blocks and (DS) now imply noise consistency, actual corrected-subset prediction consistency, target energy tightness and fitted slope/centre/process energy inputs. No component representation, prediction consistency or energy conclusion is assumed. Partial-grid nondegeneracy and final calibration remain separate.


### PartialFactorOrdering.lean

Selected factor covariance masks yield exactly the actual selected GLS/BLUP means. The full selected prediction depends only on the original likelihood summary and is measurable under measurable covariance selection. The grid and final partial-calibration assemblies are still separate.


### PartialGridSummary.lean

Actual selected-factor GLS/BLUP predictions supply summary-measurable fixed, relative and closed-indicator weights; exact identities retain thresholds, ties and quantile/range fallbacks.


### ComponentSlopeMass.lean

Measurable primitive factor arrays supply corrected-target slope measurability and bounded small-ball mass integrability; no individual component-moment hypothesis is needed. Exact flattened likelihood coordinates are measurable.


### IndicatorObservedKernel.lean

Exact row-index and normalisation transport turns both observed closed-indicator variance bounds into the actual statistic-kernel nondegeneracy, including ties.


### MLREMLPartialGrid.lean

Actual ML/REML sampling/optimisation, common fitted group blocks, (DS), and explicit corrected-target slope activity imply noise consistency and fixed/relative/indicator grid nondegeneracy. All prediction/energy inputs are derived. This concrete design has two structural columns per group; no padding equivalence is claimed.


### FactorProjection.lean

A concrete fixed-coefficient matrix proves containment in the original two-column-per-group design. Original O primary marks and the fitted/refitted Gaussian O reference equal the combined pure-error projection, including singular covariance blocks.


### MLREMLPartialCalibration.lean

The concrete two-column-per-group model now has original O conditional-statistic laws, the actual O Gaussian-reference identity, and conditional/unconditional fixed-B tie intervals and arbitrary-growing-B exact levels. Actual approximate-global ML/REML sampling, (DS), corrected-target slope activity, measurable summary selection and positive finite pure-error dimension are explicit. Fixed, relative, and mixed finite families of indicators/fixed/relative scales use one ordering and one statistic with common marks. This is not the general F/O or structurally intercept-only theorem.


### MLREMLFullIndicatorGrid.lean

Full-ordering indicator nondegeneracy follows from primitive ML/REML sampling/optimisation and slope activity without component recovery or (DS). All observed ties are included.


### FullIndicatorSummary.lean

Actual full fitted closed-indicator weights are summary-measurable and exactly equal the original-sample weights.


### MLREMLFullMixedCalibration.lean

Actual full-ordering ML/REML sampling and optimisation, slope activity and measurable summary selection imply conditional/unconditional fixed-B tie intervals and arbitrary-growing-B levels for any finite mixture of indicator, fixed positive and implemented relative scales of one statistic. All columns retain the common Gaussian draw. No (DS), component consistency or assumed (PN)/anti-concentration premise is added. This is the combined-projection result; general F/O offsets and structurally specific original-O identities remain separate.


### FactorSamplingMoments.lean

Independent finite-second-moment group coefficient vectors give the exact indexed block covariance and actual design-multiplied contribution moments/covariance. Intercept/slope correlation and singular within-group covariance are allowed; Gaussianity is unnecessary for these moment identities.


### GaussianFactorActivity.lean

Actual independent Gaussian group vectors with fixed within-factor covariance imply indexed corrected-partial and full slope activity. The omitted-factor sample means are retained. Nonzero fixed slope or positive/eventually bounded-below target slope variance suffices; (SA)/(LS) is derived.


### MLREMLGaussianPartialCalibration.lean

Complete primitive Gaussian sufficient-case assembly for original partial O statistics in the concrete two-structural-columns-per-group model. Group laws derive contribution moments, covariance positivity and corrected-target slope activity; actual ML/REML optimisation, rank/trace, (DS), summary selection and positive finite pure-error dimension then give original conditional laws, the actual O reference identity and conditional/unconditional fixed/growing-B mixed-scale calibration. No intermediate consistency, (LS)/(PN) or anti-concentration premise is assumed. Original intercept-only and mixed structural variants are now assembled separately in their corresponding modules.


### MLREMLGaussianFullCalibration.lean

Primitive independent Gaussian group vectors derive contribution moments and full activity, then the actual ML/REML full ordering has original O conditional laws, the Gaussian reference identity and mixed-scale conditional/unconditional fixed/growing-B calibration. No (DS) or fitted common-group-block restriction is used for this full-ordering result. The concrete structural design has both intercept and slope columns per group; singular true/fitted covariances are permitted.


### OrthogonalFixedSplit.lean

An invariant fixed-effect space under the original random-design residual projection yields original O = combined pure-error projection. The primary mark and actual fitted/refitted Gaussian-reference identities follow without adding random-effect columns.

- `ResidualProcesses.OrthogonalFixedSplit.inverse_fixes_original`
- `ResidualProcesses.OrthogonalFixedSplit.invariant_O_identity`
- `ResidualProcesses.OrthogonalFixedSplit.invariant_O_marks`
- `ResidualProcesses.OrthogonalFixedSplit.invariant_O_reference`

### InterceptProfileProjection.lean

Exact balanced three-profile orthogonality gives the fixed-space split for any cell-constant random design containing the intercept. The original O identity is proved using the actual design, including intercept-only designs.


### InterceptFactorDesign.lean

The actual one-column-per-group incidence design contains the intercept and has the required invariant fixed-space split. Full realised-mean slope equals the fixed slope, so a nonzero fixed slope implies activity without Gaussian random effects.


### MLREMLInterceptFullCalibration.lean

Actual ML/REML full-ordering calibration for cell-constant/intercept-only random designs containing the intercept, with nonzero fixed slope. Finite random-effect covariance, independent Gaussian errors, approximate optimisation, rank/trace, measurable summary selection and positive finite pure-error dimension yield original O conditional laws, actual O reference identity and conditional/unconditional fixed/growing-B mixed-scale calibration. No random-slope padding or component (DS) premise is used; the partial/component case is now assembled separately in `MLREMLInterceptCalibration`.


### ConditionalReferenceTransfer.lean

Uniform anti-concentration transfers from a coupled Gaussian core to the actual secondary law. Two vanishing conditional couplings give a direct primary-secondary coupling, independent of bootstrap sample size. These are ingredients of the general F/O assembly, not the completed theorem.

- `ResidualProcesses.ConditionalReferenceTransfer.interval_coupling_bound`
- `ResidualProcesses.ConditionalReferenceTransfer.uniform_anti_concentration_transfer`
- `ResidualProcesses.ConditionalReferenceTransfer.conditional_coupling_transitive`

### GaussianContractionRemainder.lean

Actual transpose coefficient maps give exact remainder variances and entropy geometry from the secondary covariance contraction. Uniform small-variance Gaussian supremum control and its random conditional-probability form follow; the actual secondary covariance is Sigma-R.

- `ResidualProcesses.GaussianContractionRemainder.transpose_map_apply`
- `ResidualProcesses.GaussianContractionRemainder.coefficient_variance`
- `ResidualProcesses.GaussianContractionRemainder.transpose_map_contraction`
- `ResidualProcesses.GaussianContractionRemainder.coefficient_process`
- `ResidualProcesses.GaussianContractionRemainder.uniform_remainder`
- `ResidualProcesses.GaussianContractionRemainder.conditional_remainder`
- `ResidualProcesses.GaussianContractionRemainder.secondary_remainder`

### GaussianContractionContinuity.lean

Uniform KS/root-CvM anti-concentration for covariance contractions is proved from the coefficient geometry. Positive core variance transfers to the actual secondary statistic, yielding atomlessness and random-grid interval/exception bounds. No anti-concentration conclusion is a premise.

- `ResidualProcesses.GaussianContractionContinuity.uniform_contraction_ks`
- `ResidualProcesses.GaussianContractionContinuity.uniform_contraction_cvm`
- `ResidualProcesses.GaussianContractionContinuity.uniform_contraction_observed_cvm`
- `ResidualProcesses.GaussianContractionContinuity.core_variance_le`
- `ResidualProcesses.GaussianContractionContinuity.uniform_secondary_bound`
- `ResidualProcesses.GaussianContractionContinuity.secondary_atomless`
- `ResidualProcesses.GaussianContractionContinuity.random_secondary_continuity`

### GeneralDiagnosticCoupling.lean

A vanishing fitted-offset grid norm and the actual small-extra-variance condition imply primary-offset and secondary/core statistic couplings. Together with the sampling-derived radial coupling these are ingredients of general F/O calibration; this module alone is not the assembled theorem.

- `ResidualProcesses.GeneralDiagnosticCoupling.offset_replacement`
- `ResidualProcesses.GeneralDiagnosticCoupling.secondary_replacement`

### GeneralScaleKernel.lean

Exact original-sample joint statistic kernels and radial-draw representation retain the primary fitted offset. The actual secondary Gaussian mark matrix gives a measurable reference kernel; one common draw preserves dependence across smoothing scales.

- `ResidualProcesses.GeneralScaleKernel.offset_measurable`
- `ResidualProcesses.GeneralScaleKernel.primary_transform_measurable`
- `ResidualProcesses.GeneralScaleKernel.actual_primary_kernel`
- `ResidualProcesses.GeneralScaleKernel.primary_kernel_radial`
- `ResidualProcesses.GeneralScaleKernel.reference_transform_measurable`
- `ResidualProcesses.GeneralScaleKernel.reference_kernel_apply`

### GeneralScaleCalibration.lean

For fixed design arrays, actual sampling gives the original conditional statistic law. Noise consistency plus explicit (GC)/(PN) derive offset/radial/secondary couplings, actual-secondary continuity and atomlessness, and conditional/unconditional fixed-B tie intervals and arbitrary-growing-B levels. This intermediate assembly assumes noise consistency; the following actual-ML/REML wrapper discharges it.

- `ResidualProcesses.GeneralScaleCalibration.general_scale_calibration`

### MLREMLGeneralCalibration.lean

The fixed-design general F/O theorem is assembled from actual approximate-global ML or orthonormal-contrast REML objectives, finite-covariance random contributions, independent Gaussian errors, rank/trace assumptions and measurable summary selection. Fitted diagnostic matrices discharge all preservation/contraction identities; noise consistency is derived. Explicit fitted (GC)/(PN) remain exactly as hypotheses of the manuscript theorem. Original conditional statistic laws and conditional/unconditional fixed/growing-B scale calibration are conclusions. This does not verify (GC) for every design or the separate covariance-rate, boundary and omitted-slope extensions.

- `ResidualProcesses.MLREMLGeneralCalibration.mlreml_general_calibration`

### InterceptFactorArrays.lean

Original one-column-per-group coefficient, covariance and BLUP identities. Scalar arrays have identically zero slope coordinates; corrected partial-target slope equals the fixed slope. GLS derives centering and the finite (DS) component bound using the original covariance and incidence matrix. Zero slope coordinates are representation bookkeeping only, not a change of diagnostic projection.


### MLREMLInterceptPrediction.lean

Actual original one-column ML/REML objectives and primitive sampling derive noise consistency, corrected subset prediction consistency, target energy and fitted grid-energy inputs under (DS). No full-prediction or component-recovery conclusion is assumed; partial-ordering calibration is assembled separately in `MLREMLInterceptCalibration`.


### PartialInterceptOrdering.lean

Exact original-design selected covariance, BLUP predictions and likelihood-summary dependence for one-column-per-group intercept fits. No structural slope columns are added.


### PartialInterceptGridSummary.lean

Measurable original intercept-only partial-ordering weights and exact summary identities for fixed positive, implemented relative and closed-indicator scales.


### MLREMLInterceptGrid.lean

Primitive actual ML/REML sampling and optimisation, (DS) and nonzero fixed slope derive corrected partial prediction, grid energy, slope activity and all three observed-grid nondegeneracy conditions with the original combined design.


### MLREMLInterceptCalibration.lean

Complete original one-column-per-group partial O assembly: finite-covariance random effects, independent Gaussian errors, actual approximate-global ML/REML, (DS), nonzero fixed slope, common fitted scalar variance per factor, rank/trace and measurable summary selection derive original conditional laws, actual Gaussian-reference identity and conditional/unconditional fixed/growing-B mixed-scale calibration. Random effects need not be Gaussian. Mixed structural intercept/slope layouts are not covered by this theorem.


### BoundaryLikelihood.lean

Finite boundary calculations: unequal-degrees pooled/unpooled global minima, likelihood-derived interior and one-sided boundary scores, clipped ML bounds, exact REML clipping, a uniform relative-eigenvalue error bound and simultaneous pooled-coordinate bounds. These are scalar objective proofs, not the complete balanced-design theorem.

- `ResidualProcesses.BoundaryLikelihood.pooled_minimum`
- `ResidualProcesses.BoundaryLikelihood.unpooled_minimum`
- `ResidualProcesses.BoundaryLikelihood.estimate_global`
- `ResidualProcesses.BoundaryLikelihood.coordinate_derivative`
- `ResidualProcesses.BoundaryLikelihood.coordinate_score`
- `ResidualProcesses.BoundaryLikelihood.coordinate_bounds`
- `ResidualProcesses.BoundaryLikelihood.coordinate_boundary`
- `ResidualProcesses.BoundaryLikelihood.coordinate_clipped_bounds`
- `ResidualProcesses.BoundaryLikelihood.loss_derivative`
- `ResidualProcesses.BoundaryLikelihood.reml_coordinate`
- `ResidualProcesses.BoundaryLikelihood.clipped_relative_error`
- `ResidualProcesses.BoundaryLikelihood.estimate_relative_error`
- `ResidualProcesses.BoundaryLikelihood.pool_between`

### BoundaryEigenvalueConsistency.lean

Scalar coordinate ML/REML global optimality and actual standard Gaussian eigenspace sampling derive relative eigenvalue consistency, permitting zero true components and diverging eigenvalues. Noise consistency is explicit at this intermediate stage. The original balanced observation design and full fitted likelihood must still be connected; this is not a completed boundary-calibration assembly.


### DiagonalLikelihood.lean

Actual matrix GLS estimator, profiled ML objective, complete orthonormal error-contrast basis and contrast REML objective for diagonal covariance in eigenspace coordinates. Determinants and inverses are proved; fixed-coordinate ML log determinants are retained.

- `ResidualProcesses.DiagonalLikelihood.diagonal_inverse`
- `ResidualProcesses.DiagonalLikelihood.diagonal_logdet`
- `ResidualProcesses.DiagonalLikelihood.estimator_identity`
- `ResidualProcesses.DiagonalLikelihood.profiled_objective`
- `ResidualProcesses.DiagonalLikelihood.contrast_basis`
- `ResidualProcesses.DiagonalLikelihood.restricted_objective`

### SpectralBoundaryLikelihood.lean

Exact complete-eigenspace matrix objectives for the balanced-boundary eigenvalue family. Actual profiled ML global optimality implies the clipped eigenvalue bounds, and actual complete-contrast REML global optimality implies its exact clipping formula. No score or objective-decomposition conclusion is assumed. Construction of these eigenspaces for the original balanced incidence design remains separate.

- `ResidualProcesses.SpectralBoundaryLikelihood.constant_positive`
- `ResidualProcesses.SpectralBoundaryLikelihood.ml_objective`
- `ResidualProcesses.SpectralBoundaryLikelihood.reml_objective`
- `ResidualProcesses.SpectralBoundaryLikelihood.sum_update`
- `ResidualProcesses.SpectralBoundaryLikelihood.constant_update`
- `ResidualProcesses.SpectralBoundaryLikelihood.ml_coordinate_objective`
- `ResidualProcesses.SpectralBoundaryLikelihood.ml_global_bounds`
- `ResidualProcesses.SpectralBoundaryLikelihood.reml_coordinate_objective`
- `ResidualProcesses.SpectralBoundaryLikelihood.reml_global_coordinate`

### OrthogonalLikelihood.lean

Exact orthogonal transport of covariance inverses/determinants, actual GLS, profiled ML and contrast REML objectives, fixed-design residual projectors, complete contrast bases and fixed-space reparametrisation identities. These bridge diagonal proofs to original coordinates once the design-specific complete eigenbasis is constructed.

- `ResidualProcesses.OrthogonalLikelihood.covariance_inverse`
- `ResidualProcesses.OrthogonalLikelihood.covariance_determinant`
- `ResidualProcesses.OrthogonalLikelihood.estimator_transform`
- `ResidualProcesses.OrthogonalLikelihood.profiled_objective`
- `ResidualProcesses.OrthogonalLikelihood.restricted_objective`
- `ResidualProcesses.OrthogonalLikelihood.residual_transform`
- `ResidualProcesses.OrthogonalLikelihood.contrast_basis_transform`
- `ResidualProcesses.OrthogonalLikelihood.fixed_space_profile`
- `ResidualProcesses.OrthogonalLikelihood.fixed_space_residual`

### PooledBoundaryConsistency.lean

Gaussian eigenspace sampling with fixed ML denominator offsets derives relative consistency of both coordinates of the explicit unequal-degrees pooled estimator. The finite error bound covers zero and positive true components and diverging group eigenvalues without requiring pooling to become rare. This remains an intermediate result until the actual original one-level likelihood and complete sampling assembly are connected.

- `ResidualProcesses.PooledBoundaryConsistency.gaussian_energy_offset`
- `ResidualProcesses.PooledBoundaryConsistency.pooled_consistency`

### SphericalRankCalibration.lean

Finite iid product ranks are conservative without atomlessness, including arbitrary ties. Exact natural-floor p-value thresholds, unconditional integration and equality of the one-scale rule to the ordinary plus-one count are proved. The scale family is within one ordering/statistic.

- `ResidualProcesses.SphericalRankCalibration.product_conservative`
- `ResidualProcesses.SphericalRankCalibration.pvalue_conservative`
- `ResidualProcesses.SphericalRankCalibration.unconditional_conservative`
- `ResidualProcesses.SphericalRankCalibration.single_scale_pvalue`

### SphericalCalibration.lean

Complete original-sample finite-grid spherical O benchmark under fixed-design containment, independent Gaussian errors, arbitrary measurable random effects, summary-measurable positive scale and grid weights, and positive pure-error dimension. The original joint conditional law, normalized actual fitted-covariance Gaussian O reference identity, conditional conservative ranks and unconditional bound for the original sample augmented by independent reference rows are derived. No covariance consistency, rank growth, moments or nondegeneracy assumption is used. Together with the one-scale count identity this covers ordinary and within-test scale ranks, including ties.

- `ResidualProcesses.SphericalCalibration.actual_spherical_calibration`

### ColumnRestriction.lean

Exact native-column reduction for literal zero columns: rank, covariance positivity, observation covariance, mean, actual ML/REML objectives, partial/full ordering matrices and original F/O diagnostics/references. Reduction of any bookkeeping covariance to its native principal block is proved. O identities require literal zero design columns and do not permit adding nonzero slope columns at zero fitted variance.


### StructuralFactorDesign.lean

Mixed structural designs mask absent slope columns to literal zero and identify the native active-column projector and rank. Supported covariance and coefficient arrays recover actual likelihood covariance, full/partial predictions, GLS/BLUP arrays and finite (DS) component recovery. One genuinely present slope factor supplies fixed-space containment, original O marks and its actual Gaussian reference. The stochastic assemblies are separate below.


### MLREMLStructuralPrediction.lean

Actual mixed-design approximate global ML/REML objectives, finite-covariance sampling, independent Gaussian errors, actual structural rank/trace and (DS) derive noise consistency, corrected subset prediction MSE, slope MSE and target/fitted energy bounds. Absent slope coefficients are zero and fitted factor covariance blocks have zero absent rows/columns. No prediction-consistency conclusion is assumed.


### MLREMLStructuralGrid.lean

The mixed-design primitive prediction result plus corrected-target slope activity yields actual observed fixed/relative/closed-indicator grid nondegeneracy for the structural combined projection. No padded-rank condition or projector equivalence with nonzero artificial columns is assumed.


### MLREMLStructuralFullCalibration.lean

Complete original-sample full-ordering O assembly for mixed structural layouts with at least one actual slope factor. Approximate ML/REML, finite-covariance sampling, independent Gaussian errors, actual rank/trace, slope activity and summary-measurable selection derive conditional and unconditional fixed/growing-B calibration for finite indicator/fixed/relative scale families, including the actual fitted Gaussian reference. No (DS) or component-variance consistency premise is required.


### MLREMLStructuralCalibration.lean

Complete corresponding selected-factor O assembly for mixed structural layouts with at least one actual slope factor. Actual ML/REML, primitive finite-covariance sampling, actual rank/trace, (DS), corrected-target slope activity, common fitted factor blocks supported on structural coordinates and summary selection derive conditional/unconditional fixed/growing-B calibration, all three scale kinds and original Gaussian references. The intercept-only structural case is covered by the separate intercept modules.


### MLREMLGaussianStructuralFull.lean

Primitive independent Gaussian group arrays in mixed structural designs derive the moment and full-slope activity inputs and hence original O full-ordering calibration, including its actual secondary reference, all three within-test scale kinds and fixed/growing bootstrap sizes. Absent slope coordinates and covariance rows/columns are zero by the structural model. At least one factor structurally includes slopes. No (DS) premise is added.


### MLREMLGaussianStructuralPartial.lean

Primitive independent Gaussian group arrays in mixed structural designs derive contribution moments and corrected-target activity, then give actual selected-factor O calibration under (DS), common fitted structural covariance blocks and the stated nonzero-mean/eventual-positive-variance condition. The actual O diagnostic/refit, conditional/unconditional ranks and all three scale kinds are retained; no activity, prediction or nondegeneracy conclusion is supplied as a premise.


### BoundaryLikelihoodUniqueness.lean

Exact nonnegative log-slack identities prove scalar and unequal-degrees pooled likelihood uniqueness. Every feasible global two-variance fit with positive sums of squares equals the explicit pooled/unpooled estimator, including equality of the unconstrained estimates. This closes the finite uniqueness step; it does not construct the original balanced-design eigenspaces.

- `ResidualProcesses.BoundaryLikelihoodUniqueness.slack_nonnegative`
- `ResidualProcesses.BoundaryLikelihoodUniqueness.slack_zero`
- `ResidualProcesses.BoundaryLikelihoodUniqueness.loss_gap`
- `ResidualProcesses.BoundaryLikelihoodUniqueness.scalar_unique`
- `ResidualProcesses.BoundaryLikelihoodUniqueness.pooled_unique`
- `ResidualProcesses.BoundaryLikelihoodUniqueness.estimate_unique`

### PooledGlobalConsistency.lean

A nonempty standard Gaussian vector has positive energy almost surely. Under Gaussian eigenspace sampling and actual global unequal-degrees scalar likelihood optimality, every constrained fit has relatively consistent group/noise eigenvalues. The optimizer formula is derived by uniqueness and the fixed denominator offsets are retained; original incidence-to-eigenspace and final F-calibration bridges remain separate.

- `ResidualProcesses.PooledGlobalConsistency.gaussian_energy_positive`
- `ResidualProcesses.PooledGlobalConsistency.global_consistency`

### BalancedCrossedCounts.lean

Exact single-group and pairwise-intersection counts are derived from the original complete crossed product layout and equal cell replication, with positive group sizes. No balance identity is supplied as an assumption in these results.

- `ResidualProcesses.BalancedCrossedCounts.product_fiber_count`
- `ResidualProcesses.BalancedCrossedCounts.product_fiber_ratio`
- `ResidualProcesses.BalancedCrossedCounts.product_pair_ratio`
- `ResidualProcesses.BalancedCrossedCounts.group_count`
- `ResidualProcesses.BalancedCrossedCounts.group_size_positive`
- `ResidualProcesses.BalancedCrossedCounts.pair_count`

### BalancedIncidenceProjection.lean

Original incidence/group-averaging matrices give symmetric idempotent constant, centred-factor and complement projectors. Uniform group/intersection counts derive orthogonality, actual ranks/degrees, covariance actions with eigenvalues t+sum(k_l u_l), t+k_l u_l and t, and commutativity at all component boundaries. Original incidence-orthogonal extra fixed columns lie in the complement and have covariance action t. The count premises are verified from complete crossing in BalancedCrossedCounts.

- `ResidualProcesses.BalancedIncidenceProjection.average_incidence`
- `ResidualProcesses.BalancedIncidenceProjection.average_symmetric`
- `ResidualProcesses.BalancedIncidenceProjection.constant_symmetric`
- `ResidualProcesses.BalancedIncidenceProjection.constant_idempotent`
- `ResidualProcesses.BalancedIncidenceProjection.average_row_sum`
- `ResidualProcesses.BalancedIncidenceProjection.average_constant`
- `ResidualProcesses.BalancedIncidenceProjection.constant_average`
- `ResidualProcesses.BalancedIncidenceProjection.average_idempotent`
- `ResidualProcesses.BalancedIncidenceProjection.average_cross`
- `ResidualProcesses.BalancedIncidenceProjection.centered_idempotent`
- `ResidualProcesses.BalancedIncidenceProjection.centered_cross`
- `ResidualProcesses.BalancedIncidenceProjection.total_count`
- `ResidualProcesses.BalancedIncidenceProjection.centered_rank`
- `ResidualProcesses.BalancedIncidenceProjection.constant_centered`
- `ResidualProcesses.BalancedIncidenceProjection.covariance_averages`
- `ResidualProcesses.BalancedIncidenceProjection.averages_commute`
- `ResidualProcesses.BalancedIncidenceProjection.covariances_commute`
- `ResidualProcesses.BalancedIncidenceProjection.average_centered`
- `ResidualProcesses.BalancedIncidenceProjection.covariance_constant`
- `ResidualProcesses.BalancedIncidenceProjection.covariance_centered`
- `ResidualProcesses.BalancedIncidenceProjection.complement_constant`
- `ResidualProcesses.BalancedIncidenceProjection.complement_average`
- `ResidualProcesses.BalancedIncidenceProjection.covariance_complement`
- `ResidualProcesses.BalancedIncidenceProjection.complement_projector`
- `ResidualProcesses.BalancedIncidenceProjection.centered_complement`
- `ResidualProcesses.BalancedIncidenceProjection.constant_rank`
- `ResidualProcesses.BalancedIncidenceProjection.complement_rank`
- `ResidualProcesses.BalancedIncidenceProjection.within_average`
- `ResidualProcesses.BalancedIncidenceProjection.within_complement`
- `ResidualProcesses.BalancedIncidenceProjection.covariance_within`

### OrthogonalBlockBasis.lean

An orthonormal basis of each symmetric idempotent block is constructed using complete contrasts of its complementary matrix. Coordinate dimension equals actual projector rank. Orthogonal complete blocks give an assembled matrix orthonormal on both sides and exact covariance diagonalization. This constructs a basis rather than assuming one; the design-specific blocks and fixed-column split are separate.

- `ResidualProcesses.OrthogonalBlockBasis.projector_residual`
- `ResidualProcesses.OrthogonalBlockBasis.basis_orthonormal`
- `ResidualProcesses.OrthogonalBlockBasis.basis_spans`
- `ResidualProcesses.OrthogonalBlockBasis.dimension_rank`
- `ResidualProcesses.OrthogonalBlockBasis.projector_basis`
- `ResidualProcesses.OrthogonalBlockBasis.basis_orthogonal`
- `ResidualProcesses.OrthogonalBlockBasis.assembled_spans`
- `ResidualProcesses.OrthogonalBlockBasis.assembled_orthonormal`
- `ResidualProcesses.OrthogonalBlockBasis.covariance_columns`
- `ResidualProcesses.OrthogonalBlockBasis.covariance_diagonalization`

### BalancedCrossedSpectrum.lean

Original complete crossed layouts with positive group counts and equal positive replication derive all projection/count identities, a complete orthonormal coordinate matrix and actual observation-covariance diagonalization. Constant, centred-factor and complement dimensions are exactly 1, m_l-1 and n-1-sum(m_l-1). All candidate covariances commute, including zero components. Fixed-column splitting, original likelihood/sampling transfer and final calibration are not conclusions of this theorem.

- `ResidualProcesses.BalancedCrossedSpectrum.block_properties`
- `ResidualProcesses.BalancedCrossedSpectrum.covariance_actions`
- `ResidualProcesses.BalancedCrossedSpectrum.actual_diagonalization`
- `ResidualProcesses.BalancedCrossedSpectrum.actual_commutation`
- `ResidualProcesses.BalancedCrossedSpectrum.constant_dimension`
- `ResidualProcesses.BalancedCrossedSpectrum.factor_dimension`
- `ResidualProcesses.BalancedCrossedSpectrum.complement_dimension`

### ProjectorFixedSplit.lean

The fitted projector is constructed from the actual fixed columns. If those columns lie in a symmetric covariance eigenspace, it splits into fitted and remaining orthogonal projectors, with the exact fixed and residual degrees and preserved covariance action. Other eigenspaces remain orthogonal to both pieces. This is a finite bridge for the original balanced likelihood, not a full stochastic calibration theorem.

- `ResidualProcesses.ProjectorFixedSplit.fixed_symmetric`
- `ResidualProcesses.ProjectorFixedSplit.fixed_idempotent`
- `ResidualProcesses.ProjectorFixedSplit.fixed_design`
- `ResidualProcesses.ProjectorFixedSplit.fixed_rank`
- `ResidualProcesses.ProjectorFixedSplit.fixed_inside`
- `ResidualProcesses.ProjectorFixedSplit.remaining_projector`
- `ResidualProcesses.ProjectorFixedSplit.split_orthogonal`
- `ResidualProcesses.ProjectorFixedSplit.remaining_rank`
- `ResidualProcesses.ProjectorFixedSplit.covariance_split`
- `ResidualProcesses.ProjectorFixedSplit.orthogonal_split`

### IsometricLikelihood.lean

Exact original profiled ML and complete-contrast REML transport through a constructed two-sided orthonormal coordinate matrix, even when row and column index types differ. Coordinate count, determinant/inverse and residual-space transport are proved.

- `ResidualProcesses.IsometricLikelihood.coordinate_count`
- `ResidualProcesses.IsometricLikelihood.covariance_determinant`
- `ResidualProcesses.IsometricLikelihood.covariance_inverse`
- `ResidualProcesses.IsometricLikelihood.estimator_transform`
- `ResidualProcesses.IsometricLikelihood.profiled_objective`
- `ResidualProcesses.IsometricLikelihood.restricted_objective`
- `ResidualProcesses.IsometricLikelihood.residual_transform`
- `ResidualProcesses.IsometricLikelihood.contrast_basis_transform`

### BalancedFixedSpace.lean

The original intercept and incidence-orthogonal within fixed columns have their constructed fitted projector. Reciprocal column representations establish equality of actual profiled objectives and residual projectors for the constructed orthonormal fixed basis.

- `ResidualProcesses.BalancedFixedSpace.intercept_residual`
- `ResidualProcesses.BalancedFixedSpace.design_projection`
- `ResidualProcesses.BalancedFixedSpace.factor_through`
- `ResidualProcesses.BalancedFixedSpace.fitted_representations`
- `ResidualProcesses.BalancedFixedSpace.profiled_basis`
- `ResidualProcesses.BalancedFixedSpace.residual_basis`

### BalancedCrossedFixedSpectrum.lean

Original complete crossing and incidence-orthogonal within fixed columns construct mutually orthogonal constant, fitted-within, centred-factor and remaining-error blocks. Exact covariance actions, original fitted projector and all degrees are derived from the original fixed design.

- `ResidualProcesses.BalancedCrossedFixedSpectrum.within_space`
- `ResidualProcesses.BalancedCrossedFixedSpectrum.block_properties`
- `ResidualProcesses.BalancedCrossedFixedSpectrum.covariance_actions`
- `ResidualProcesses.BalancedCrossedFixedSpectrum.actual_fitted_projection`
- `ResidualProcesses.BalancedCrossedFixedSpectrum.within_injective`
- `ResidualProcesses.BalancedCrossedFixedSpectrum.constant_dimension`
- `ResidualProcesses.BalancedCrossedFixedSpectrum.within_dimension`
- `ResidualProcesses.BalancedCrossedFixedSpectrum.factor_dimension`
- `ResidualProcesses.BalancedCrossedFixedSpectrum.error_dimension`

### PartitionedSpectralLikelihood.lean

Constructed projection blocks partition into actual fitted and complete-error coordinates. Their original covariance diagonalization and positivity, original fixed-space identification, actual ML/REML objective decompositions and residual mean annihilation are proved.

- `ResidualProcesses.PartitionedSpectralLikelihood.coordinate_reindex`
- `ResidualProcesses.PartitionedSpectralLikelihood.assembled_projection`
- `ResidualProcesses.PartitionedSpectralLikelihood.coordinate_orthogonal`
- `ResidualProcesses.PartitionedSpectralLikelihood.covariance_diagonalization`
- `ResidualProcesses.PartitionedSpectralLikelihood.covariance_positive`
- `ResidualProcesses.PartitionedSpectralLikelihood.actual_contrasts`
- `ResidualProcesses.PartitionedSpectralLikelihood.error_block_annihilates`
- `ResidualProcesses.PartitionedSpectralLikelihood.actual_ml`
- `ResidualProcesses.PartitionedSpectralLikelihood.actual_reml`

### BalancedCrossedLikelihood.lean

Actual original-observation balanced crossed ML and complete-contrast REML losses are derived, with the explicit invertible variance/eigenvalue parametrisation, all fitted ML log terms and correct degrees. Global original-likelihood comparisons give finite clipped ML bounds and exact clipped REML factor estimates. No original objective decomposition or scalar optimality premise is substituted for these conclusions.

- `ResidualProcesses.BalancedCrossedLikelihood.variances_nonnegative`
- `ResidualProcesses.BalancedCrossedLikelihood.original_covariance`
- `ResidualProcesses.BalancedCrossedLikelihood.covariance_actions`
- `ResidualProcesses.BalancedCrossedLikelihood.blockValues_positive`
- `ResidualProcesses.BalancedCrossedLikelihood.actual_contrasts`
- `ResidualProcesses.BalancedCrossedLikelihood.ml_objective`
- `ResidualProcesses.BalancedCrossedLikelihood.reml_objective`
- `ResidualProcesses.BalancedCrossedLikelihood.ml_coordinate_comparison`
- `ResidualProcesses.BalancedCrossedLikelihood.ml_coordinate_bounds`
- `ResidualProcesses.BalancedCrossedLikelihood.reml_coordinate_comparison`
- `ResidualProcesses.BalancedCrossedLikelihood.reml_coordinate_value`

### GaussianEigenspaceSampling.lean

The constructed eigen-coordinates have the derived product standard Gaussian law under the original centered Gaussian response/covariance sampling assumptions. Exact score-energy identities, fixed-mean removal and increasing-dimension relative energy concentration are proved; no projected chi-square law or energy convergence is assumed.

- `ResidualProcesses.GaussianEigenspaceSampling.coordinate_covariance`
- `ResidualProcesses.GaussianEigenspaceSampling.standardized_covariance`
- `ResidualProcesses.GaussianEigenspaceSampling.standardized_law`
- `ResidualProcesses.GaussianEigenspaceSampling.coordinate_energy`
- `ResidualProcesses.GaussianEigenspaceSampling.mean_removed`
- `ResidualProcesses.GaussianEigenspaceSampling.energy_concentration`

### BalancedCrossedSampling.lean

Original balanced crossed observation covariance and Gaussian response sampling imply standard Gaussian factor/error coordinates and exact likelihood energies. The original intercept and within fixed means are annihilated by the actual constructed residual blocks. This does not yet assemble noise consistency, whole-covariance convergence or final F calibration.

- `ResidualProcesses.BalancedCrossedSampling.residual_mean_zero`
- `ResidualProcesses.BalancedCrossedSampling.residual_block_sampling`

### BalancedOneLevelLikelihood.lean

The native original one-level ML/REML objectives have the exact unequal log-degree coefficients. Positive score energies and original global likelihood optimality give the unique constrained pooled optimizer. Original error-degree identity and growth are derived from group count tending to infinity and at least two observations per group.

- `ResidualProcesses.BalancedOneLevelLikelihood.constant_value`
- `ResidualProcesses.BalancedOneLevelLikelihood.ml_objective`
- `ResidualProcesses.BalancedOneLevelLikelihood.reml_objective`
- `ResidualProcesses.BalancedOneLevelLikelihood.ml_global_optimizer`
- `ResidualProcesses.BalancedOneLevelLikelihood.reml_global_optimizer`
- `ResidualProcesses.BalancedOneLevelLikelihood.error_degrees_identity`
- `ResidualProcesses.BalancedOneLevelLikelihood.factor_degrees_growth`
- `ResidualProcesses.BalancedOneLevelLikelihood.error_degrees_growth`

### SpectralRelativeCovariance.lean

Actual commuting projection algebras determine the principal symmetric square root and its genuine inverse. Exact original relative-covariance formula, dimension-free Euclidean operator norm bound and whole-covariance convergence from finitely many relative eigenvalue limits are proved. The scope explicitly uses L2 operator norms, not entrywise matrix norms.

- `ResidualProcesses.SpectralRelativeCovariance.covariance_sum`
- `ResidualProcesses.SpectralRelativeCovariance.spectral_mul`
- `ResidualProcesses.SpectralRelativeCovariance.spectral_one`
- `ResidualProcesses.SpectralRelativeCovariance.projector_nonnegative`
- `ResidualProcesses.SpectralRelativeCovariance.spectral_nonnegative`
- `ResidualProcesses.SpectralRelativeCovariance.principal_sqrt`
- `ResidualProcesses.SpectralRelativeCovariance.inverse_principal_sqrt`
- `ResidualProcesses.SpectralRelativeCovariance.relative_error`
- `ResidualProcesses.SpectralRelativeCovariance.projector_norm_le`
- `ResidualProcesses.SpectralRelativeCovariance.relative_norm_bound`
- `ResidualProcesses.SpectralRelativeCovariance.relative_convergence`

### BalancedOneLevelConsistency.lean

The one-level relative-covariance assertion in cor:balanced-boundary-F is assembled from the original centered Gaussian observation law/covariance, original [1,X_W] design, group count growth, group size at least two, and global actual matrix ML/complete-contrast REML optimality. Actual score laws/energies, unequal-degrees optimizer, noise and eigenvalue consistency, and whole principal-root relative covariance convergence are derived. Finite positive residual/factor degree restrictions are removed by a proved tail argument. The Gaussian observation premise is the marginal original Gaussian model; no projected Gaussian law, component consistency or fitted-versus-oracle comparison is imposed. This does not prove the multi-level crossed part or the final F calibration assertion.

- `ResidualProcesses.BalancedOneLevelConsistency.actual_consistency`
- `ResidualProcesses.BalancedOneLevelConsistency.consistency`
- `ResidualProcesses.BalancedOneLevelConsistency.relative_covariance_consistency`

### BalancedCrossedNoiseComparison.lean

Original balanced crossed matrix ML/complete-contrast REML objective lower bounds and true-candidate identity give the scalar noise comparison. Correct likelihood degrees and all native fitted-space log terms are retained; no estimator consistency is assumed.

- `ResidualProcesses.BalancedCrossedNoiseComparison.factor_energy_nonnegative`
- `ResidualProcesses.BalancedCrossedNoiseComparison.noise_lower_bound`
- `ResidualProcesses.BalancedCrossedNoiseComparison.candidate_identity`
- `ResidualProcesses.BalancedCrossedNoiseComparison.actual_comparison`

### BalancedCrossedGrowth.lean

Exact complete-cross counts imply growing group sizes, negligible factor degrees, error/likelihood fractions tending to one, and diverging actual error/likelihood degrees. All factor counts diverge, but no comparability or log(n) rank restriction is imposed.

- `ResidualProcesses.BalancedCrossedGrowth.group_size_product`
- `ResidualProcesses.BalancedCrossedGrowth.group_size_ge_other`
- `ResidualProcesses.BalancedCrossedGrowth.group_size_growth`
- `ResidualProcesses.BalancedCrossedGrowth.group_fraction_zero`
- `ResidualProcesses.BalancedCrossedGrowth.factor_fraction_zero`
- `ResidualProcesses.BalancedCrossedGrowth.observation_growth`
- `ResidualProcesses.BalancedCrossedGrowth.observation_positive`
- `ResidualProcesses.BalancedCrossedGrowth.factor_sum_fraction_zero`
- `ResidualProcesses.BalancedCrossedGrowth.likelihood_degrees`
- `ResidualProcesses.BalancedCrossedGrowth.error_fraction_one`
- `ResidualProcesses.BalancedCrossedGrowth.degrees_fraction_one`
- `ResidualProcesses.BalancedCrossedGrowth.error_likelihood_ratio_one`
- `ResidualProcesses.BalancedCrossedGrowth.nat_growth_from_ratio`
- `ResidualProcesses.BalancedCrossedGrowth.error_degrees_growth`
- `ResidualProcesses.BalancedCrossedGrowth.likelihood_degrees_growth`
- `ResidualProcesses.BalancedCrossedGrowth.factor_likelihood_fraction_zero`

### BalancedCrossedLogPenalty.lean

The actual complete-cross true-candidate log penalty vanishes relative to observation count and actual likelihood degrees under bounded original component variances. Arbitrarily different factor growth rates and zero components are allowed.

- `ResidualProcesses.BalancedCrossedLogPenalty.log_over_growth`
- `ResidualProcesses.BalancedCrossedLogPenalty.factor_penalty_zero`
- `ResidualProcesses.BalancedCrossedLogPenalty.constant_envelope`
- `ResidualProcesses.BalancedCrossedLogPenalty.constant_penalty_zero`
- `ResidualProcesses.BalancedCrossedLogPenalty.total_penalty_zero`
- `ResidualProcesses.BalancedCrossedLogPenalty.likelihood_penalty_zero`

### FiniteProbabilitySums.lean

Finite sums preserve outer-probability smallness without measurability or independence assumptions; the empty sum is included.

- `ResidualProcesses.FiniteProbabilitySums.small_sum`

### BalancedCrossedNoiseConsistency.lean

Original centered Gaussian response sampling, actual incidence-orthogonal full-rank fixed design, diverging factor counts and bounded component variances supply candidate moments, positive residual energy and actual ML/REML noise consistency. Only a fitted-versus-true objective comparison is needed. Finite degree restrictions are removed by a proved tail argument.


### BalancedConstantConsistency.lean

Relative consistency of noise and centered-factor covariance eigenvalues implies relative consistency of the coupled constant-space eigenvalue. Its true eigenvalue weights lie in [0,1]; no absolute eigenvalue bound or separation from a variance-component boundary is assumed.


### BalancedCrossedConsistency.lean

The multi-level complete-cross covariance assertion in cor:balanced-boundary-F is assembled from original Gaussian response sampling, actual global matrix ML/complete-contrast REML fitting, full-rank incidence-orthogonal fixed design, bounded component variances and divergence of every group count. Actual noise/factor eigenvalue consistency, the coupled constant eigenvalue, and whole principal-root relative covariance convergence follow. Finite degree conditions are derived eventually. No noise or component consistency, projected Gaussian law or scalar optimizer is assumed. This does not prove final F calibration or the general covariance-rate extension.


### MovingNoiseLikelihood.lean

lem:omitted-slope-fit: scalar likelihood comparison with a positive bounded moving pseudo-variance target. Sampling, objective and remainder premises remain separate obligations; this is not the complete omitted-slope fit theorem.

- `ResidualProcesses.MovingNoiseLikelihood.relative_consistency`
- `ResidualProcesses.MovingNoiseLikelihood.absolute_of_relative`
- `ResidualProcesses.MovingNoiseLikelihood.comparison`

### RepeatedProfileDesign.lean

lem:omitted-slope-fit and thm:omitted-slope-diagnostics: actual repeated {-1,0,1} profile moments, original random-intercept orthogonality, group-slope Gram identity and fixed-slope span. These are finite native-design identities.

- `ResidualProcesses.RepeatedProfileDesign.sum_profile`
- `ResidualProcesses.RepeatedProfileDesign.sum_profile_sq`
- `ResidualProcesses.RepeatedProfileDesign.sum_quadratic`
- `ResidualProcesses.RepeatedProfileDesign.profile_quadratic_orthogonal`
- `ResidualProcesses.RepeatedProfileDesign.quadratic_energy`
- `ResidualProcesses.RepeatedProfileDesign.intercept_within`
- `ResidualProcesses.RepeatedProfileDesign.intercept_slope`
- `ResidualProcesses.RepeatedProfileDesign.slope_gram`
- `ResidualProcesses.RepeatedProfileDesign.slope_spans_within`

### ScaledGramProjection.lean

lem:omitted-slope-fit: a positive scalar native Gram matrix identifies the constructed column-space projector, full column rank and covariance scale. This generic finite matrix component assumes the stated Gram identity.

- `ResidualProcesses.ScaledGramProjection.injective`
- `ResidualProcesses.ScaledGramProjection.projection`
- `ResidualProcesses.ScaledGramProjection.rank`
- `ResidualProcesses.ScaledGramProjection.covariance`

### OmittedSlopeGeometry.lean

lem:omitted-slope-fit: native omitted-slope E/H projectors, exact ranks, orthogonality and decomposition, actual covariance eigenvalues, full rank of [1,x], mean removal and exact kappa group-size normalization. No projected subspace identity is imposed. This verifies the geometric part, not estimator consistency, conditional directions or power.

- `ResidualProcesses.OmittedSlopeGeometry.within_gram`
- `ResidualProcesses.OmittedSlopeGeometry.within_injective`
- `ResidualProcesses.OmittedSlopeGeometry.slopeScale_positive`
- `ResidualProcesses.OmittedSlopeGeometry.slope_projection`
- `ResidualProcesses.OmittedSlopeGeometry.slope_contains_within`
- `ResidualProcesses.OmittedSlopeGeometry.E_projector`
- `ResidualProcesses.OmittedSlopeGeometry.complement_contains_slope`
- `ResidualProcesses.OmittedSlopeGeometry.H_projector`
- `ResidualProcesses.OmittedSlopeGeometry.decomposition`
- `ResidualProcesses.OmittedSlopeGeometry.E_rank`
- `ResidualProcesses.OmittedSlopeGeometry.H_rank`
- `ResidualProcesses.OmittedSlopeGeometry.orthogonal`
- `ResidualProcesses.OmittedSlopeGeometry.covariance_actions`
- `ResidualProcesses.OmittedSlopeGeometry.slope_annihilated`
- `ResidualProcesses.OmittedSlopeGeometry.design_injective`
- `ResidualProcesses.OmittedSlopeGeometry.mean_annihilated`
- `ResidualProcesses.OmittedSlopeGeometry.repeated_slope_scale`
- `ResidualProcesses.OmittedSlopeGeometry.repeated_energy_positive`

### OmittedSlopeSampling.lean

lem:omitted-slope-fit: original centered Gaussian response and actual omitted-slope covariance imply product-Gaussian score/energy laws and independence of the two observed residual energies. The actual fixed mean is removed. The conditional direction/summary law and estimator/power assemblies remain unverified.

- `ResidualProcesses.OmittedSlopeSampling.projection_energy`
- `ResidualProcesses.OmittedSlopeSampling.block_sampling`
- `ResidualProcesses.OmittedSlopeSampling.blocks_independent`
- `ResidualProcesses.OmittedSlopeSampling.energies_independent`
- `ResidualProcesses.OmittedSlopeSampling.residual_energy`

### OmittedSlopeGrowth.lean

lem:omitted-slope-fit: exact native E/H dimensions, pure-error fraction, divergence of both residual dimensions and kappa(1-1/m_l) slope-energy coefficient. Only positive replication and diverging factor counts are required, with arbitrary relative growth.

- `ResidualProcesses.OmittedSlopeGrowth.E_dimension`
- `ResidualProcesses.OmittedSlopeGrowth.H_dimension`
- `ResidualProcesses.OmittedSlopeGrowth.H_fraction`
- `ResidualProcesses.OmittedSlopeGrowth.dimensions_growth`
- `ResidualProcesses.OmittedSlopeGrowth.slope_energy_fraction`

### WeightedGaussianEnergy.lean

lem:omitted-slope-fit: relative product-Gaussian energy convergence needs only eventual positivity. Bounded normalized mean energy suffices for centered-energy concentration even if the eigenvalue diverges. Native sampling and coefficient bounds are supplied separately in OmittedSlopeEnergy.

- `ResidualProcesses.WeightedGaussianEnergy.relative_energy`
- `ResidualProcesses.WeightedGaussianEnergy.weighted_relative`
- `ResidualProcesses.WeightedGaussianEnergy.centered_energy`

### OmittedSlopeEnergy.lean

lem:omitted-slope-fit: complete native residual-energy concentration S/n-(sigma^2+(2/3)tau_n^2) -> 0 from original Gaussian response/covariance, bounded nonnegative slope variance, positive replication, and diverging crossed factor counts. No projected-law, dimension, growth-comparability or constant pseudo-variance premise is imposed. This does not yet verify the complete estimator, conditional directions or power claims.

- `ResidualProcesses.OmittedSlopeEnergy.residual_energy_consistency`

### OmittedSlopeFactorSampling.lean

lem:omitted-slope-fit: native intercept-factor covariance actions and Gaussian likelihood energy laws under the original omitted-slope covariance, including fixed-mean removal. Omitted slopes do not change these factor energy eigenvalues.

- `ResidualProcesses.OmittedSlopeFactorSampling.factor_covariance`
- `ResidualProcesses.OmittedSlopeFactorSampling.factor_sampling`

### MovingCrossedCandidate.lean

lem:omitted-slope-fit: moving feasible noise candidates above the observation-noise floor have no greater relative log determinant than the fixed-floor candidate. The actual ML/REML log penalty vanishes per native likelihood degree.

- `ResidualProcesses.MovingCrossedCandidate.log_ratio_bounds`
- `ResidualProcesses.MovingCrossedCandidate.log_penalty_bounds`
- `ResidualProcesses.MovingCrossedCandidate.penalty_zero`

### MovingNoiseNormalization.lean

lem:omitted-slope-fit: observation-scale energy concentration transfers to actual likelihood degrees and a positive moving target. The likelihood comparison needs hold only eventually; no finite initial positive-degree condition is imposed.

- `ResidualProcesses.MovingNoiseNormalization.energy_transfer`
- `ResidualProcesses.MovingNoiseNormalization.comparison_eventually`

### OmittedSlopeCandidateMoments.lean

lem:omitted-slope-fit: original Gaussian sampling with the omitted-slope covariance supplies negligible actual intercept-factor candidate quadratic cost per ML/REML degree. The candidate noise floor is at least the true observation-noise variance; component variances may be zero and growth rates unequal.

- `ResidualProcesses.OmittedSlopeCandidateMoments.factor_cost_small`

### OmittedSlopeNoiseConsistency.lean

lem:omitted-slope-fit, noise-variance assertion: the complete native original-Gaussian-sampling to actual matrix ML/complete-contrast REML comparison assembly proves fitted noise minus sigma^2+(2/3)tau_n^2 is small. The original within profile, full fixed rank, E/H geometry and dimensions, sampling laws, moving residual-energy target, candidate log and quadratic costs, positive energy and likelihood degrees on a derived tail are all discharged. Bounded nonnegative slope variances need not converge; group growth may differ. A feasible fit beating the moving candidate is sufficient, so every global fit is included. This does not verify fixed/intercept-component consistency, exact summary-conditioned directions, or the final diagnostics/power theorem.

- `ResidualProcesses.OmittedSlopeNoiseConsistency.consistency`

### BoundaryComponentConsistency.lean

lem:omitted-slope-fit: scalar clipped likelihood bounds and actual Gaussian factor energies imply absolute variance-component consistency even if the fitted noise has a bounded inflated moving target. Growing original group sizes remove the fitted-noise bias. Zero true components and finite initial zero factor degrees are allowed; native objective/sampling connections are supplied in OmittedSlopeComponentConsistency.

- `ResidualProcesses.BoundaryComponentConsistency.component_error_bound`
- `ResidualProcesses.BoundaryComponentConsistency.consistency`
- `ResidualProcesses.BoundaryComponentConsistency.noise_over_size`
- `ResidualProcesses.BoundaryComponentConsistency.consistency_eventually`

### OmittedSlopeComponentConsistency.lean

lem:omitted-slope-fit, noise and original intercept-variance assertions: a complete native assembly from original Gaussian response/covariance and feasible global actual matrix ML or complete-contrast REML fitting. It derives the moving pseudo-noise limit and recovery of every fixed nonnegative intercept variance, including zero components, without relative growth restrictions or finite initial positive-degree assumptions. Native Gaussian factor laws, scalar coordinate optimality and clipped bounds are derived. This module does not verify fixed-coefficient or conditional-direction assertions; the subsequent coefficient/conditional modules supply the explicitly mapped additional coverage. The final diagnostics/power theorem remains open.

- `ResidualProcesses.OmittedSlopeComponentConsistency.consistency`

### InvariantGLS.lean

lem:omitted-slope-fit: actual full-rank GLS equals OLS whenever a positive covariance commutes with the fixed-design projector. This is a finite matrix component; native invariance is supplied separately.

- `ResidualProcesses.InvariantGLS.ols_projection`
- `ResidualProcesses.InvariantGLS.inverse_commutes`
- `ResidualProcesses.InvariantGLS.estimator_eq_ols`

### OmittedSlopeGLS.lean

lem:omitted-slope-fit: every feasible original crossed-intercept covariance preserves the actual [1,x] fixed space. The actual GLS estimator equals OLS, including data-dependent covariance fits and boundary components.

- `ResidualProcesses.OmittedSlopeGLS.estimator_eq_ols`
- `ResidualProcesses.OmittedSlopeGLS.repeated_estimator_eq_ols`

### RepeatedProfileOLS.lean

lem:omitted-slope-fit: actual OLS on native repeated profiles equals the grand-mean and profile averages. Full rank, left inverse and orthogonal fitted projection are derived from the profile moments.

- `ResidualProcesses.RepeatedProfileOLS.column_sum`
- `ResidualProcesses.RepeatedProfileOLS.column_energy`
- `ResidualProcesses.RepeatedProfileOLS.averages_left_inverse`
- `ResidualProcesses.RepeatedProfileOLS.averages_symmetric`
- `ResidualProcesses.RepeatedProfileOLS.estimator`

### OmittedSlopeCoefficientMoments.lean

lem:omitted-slope-fit: original omitted-slope covariance gives exact fixed-column actions, averaging covariance, and original Gaussian coefficient-error second moments. The reduced variances are t/N+sum(u_l/m_l) and t/B+tau/m_l. Actual feasible GLS errors equal these averages of the sampling noise.

- `ResidualProcesses.OmittedSlopeCoefficientMoments.averages_transpose`
- `ResidualProcesses.OmittedSlopeCoefficientMoments.fixed_actions`
- `ResidualProcesses.OmittedSlopeCoefficientMoments.averaging_covariance`
- `ResidualProcesses.OmittedSlopeCoefficientMoments.coefficient_variances`
- `ResidualProcesses.OmittedSlopeCoefficientMoments.reduced_variances`
- `ResidualProcesses.OmittedSlopeCoefficientMoments.sampling_moments`
- `ResidualProcesses.OmittedSlopeCoefficientMoments.fitted_error`

### OmittedSlopeCoefficientConsistency.lean

lem:omitted-slope-fit, fixed-coefficient assertions: complete native original-sampling assembly proves actual feasible GLS equals OLS and each coefficient error vanishes in probability. No likelihood optimality, relative growth restriction, coefficient-consistency input or convergence of bounded omitted variance is required. Original second moments are derived. Other parts of the lemma are assembled in separate modules.

- `ResidualProcesses.OmittedSlopeCoefficientConsistency.repeated_profile_energy`
- `ResidualProcesses.OmittedSlopeCoefficientConsistency.variance_limits`
- `ResidualProcesses.OmittedSlopeCoefficientConsistency.consistency`

### GaussianTwoBlockConditioning.lean

lem:omitted-slope-fit: two independent standard Gaussian blocks have independent uniform directions conditional jointly on both radii and a summary jointly independent of both blocks. The two-sphere conditional kernel is derived, including arbitrary measurable coarsening and fitted transformations. Native covariance independence and mark reconstruction are separate obligations.

- `ResidualProcesses.GaussianTwoBlockConditioning.product_joint`
- `ResidualProcesses.GaussianTwoBlockConditioning.polar_measurable`
- `ResidualProcesses.GaussianTwoBlockConditioning.polar_summary`
- `ResidualProcesses.GaussianTwoBlockConditioning.two_block_joint`
- `ResidualProcesses.GaussianTwoBlockConditioning.two_block_conditional`

### GaussianTwoEigenspaces.lean

lem:omitted-slope-fit: native orthogonal covariance eigenspaces have independent standardized Gaussian coordinates, jointly independent of the complementary original response. These conclusions follow from original Gaussian sampling and matrix eigen-actions; they are not independence premises in the native assembly.

- `ResidualProcesses.GaussianTwoEigenspaces.covariance_basis`
- `ResidualProcesses.GaussianTwoEigenspaces.cross_covariance`
- `ResidualProcesses.GaussianTwoEigenspaces.complement_cross`
- `ResidualProcesses.GaussianTwoEigenspaces.independent`
- `ResidualProcesses.GaussianTwoEigenspaces.summary_independent`

### EigenspacePolarReconstruction.lean

lem:omitted-slope-fit: standardized native eigenspace coordinates have Euclidean Gaussian law; their norm gives exact observed projected energy and reconstructs the original projection by its radius and unit direction. The origin is null in positive native dimension.

- `ResidualProcesses.EigenspacePolarReconstruction.coordinates_measurable`
- `ResidualProcesses.EigenspacePolarReconstruction.coordinates_law`
- `ResidualProcesses.EigenspacePolarReconstruction.energy`
- `ResidualProcesses.EigenspacePolarReconstruction.reconstruction`
- `ResidualProcesses.EigenspacePolarReconstruction.radius_eq_norm`
- `ResidualProcesses.EigenspacePolarReconstruction.coordinates_nonzero`

### GaussianTwoBlockMarks.lean

lem:omitted-slope-fit: complete original-Gaussian-sample conditional kernel for two projected residual blocks, retaining the actual complementary response and both observed energies. It derives joint independence, polar laws, energy identities and actual mark reconstruction from covariance/projector identities and mean annihilation. Positive native dimensions are explicit.

- `ResidualProcesses.GaussianTwoBlockMarks.summary_measurable`
- `ResidualProcesses.GaussianTwoBlockMarks.marks_measurable`
- `ResidualProcesses.GaussianTwoBlockMarks.conditional_kernel`

### OmittedSlopeConditional.lean

lem:omitted-slope-fit, conditional residual-vector component: original omitted-slope sampling gives the parameter-free two-sphere kernel for R*y/scale conditional on the actual complementary response and E/H energies. Geometry, covariance actions and fixed-mean removal are discharged natively, and positive dimensions are derived on an asymptotic tail. This module alone is not the complete manuscript conditional diagnostic assertion. The subsequent native diagnostic, summary and fresh-Gaussian modules connect its actual O marks and fitted parameters. The current manuscript conditions directly on (I-R)y and both energies.

- `ResidualProcesses.OmittedSlopeConditional.conditional_kernel`
- `ResidualProcesses.OmittedSlopeConditional.positive_dimensions_eventually`

### OmittedSlopeLikelihoodSummary.lean

lem:omitted-slope-fit: every feasible actual matrix ML or complete-contrast REML objective factors through the complementary response and both native observed energies. Factor energies and residual-energy identities are proved; no direction-dependent likelihood term remains. This does not itself prove the selected fitting or diagnostic-ordering identity.

- `ResidualProcesses.OmittedSlopeLikelihoodSummary.factor_annihilates_residual`
- `ResidualProcesses.OmittedSlopeLikelihoodSummary.factor_energy_summary`
- `ResidualProcesses.OmittedSlopeLikelihoodSummary.error_energy_summary`
- `ResidualProcesses.OmittedSlopeLikelihoodSummary.objective_summary`

### BalancedStackedIncidence.lean

lem:omitted-slope-fit: constructs the actual original stacked random-intercept columns. Native incidence Gram matrices, ANOVA residual projection, fixed intercept representation, literal zero fixed-column reduction, combined residual R, fixed-space invariance and both original primary O and fitted-Gaussian reference matrices are derived. Singular/zero fitted components are allowed through arbitrary nonnegative native component covariance.

- `ResidualProcesses.BalancedStackedIncidence.design_mulVec`
- `ResidualProcesses.BalancedStackedIncidence.incidence_gram`
- `ResidualProcesses.BalancedStackedIncidence.average_fixes_incidence`
- `ResidualProcesses.BalancedStackedIncidence.complement_incidence`
- `ResidualProcesses.BalancedStackedIncidence.residual`
- `ResidualProcesses.BalancedStackedIncidence.intercept_represented`
- `ResidualProcesses.BalancedStackedIncidence.intercept_annihilated`
- `ResidualProcesses.BalancedStackedIncidence.zero_column_residual`
- `ResidualProcesses.BalancedStackedIncidence.projected_fixed`
- `ResidualProcesses.BalancedStackedIncidence.noise_projection`
- `ResidualProcesses.BalancedStackedIncidence.fixed_split`
- `ResidualProcesses.BalancedStackedIncidence.diagnostic_matrices`

### BalancedComponentCovariance.lean

lem:omitted-slope-fit: the native stacked component covariance equals the sum of original factor incidence covariances. Every feasible spectral fit gives a nonnegative relative component matrix, and its relative observation covariance times fitted noise is exactly the actual fitted covariance used in ML/REML.

- `ResidualProcesses.BalancedComponentCovariance.positive`
- `ResidualProcesses.BalancedComponentCovariance.contribution`
- `ResidualProcesses.BalancedComponentCovariance.relative_positive`
- `ResidualProcesses.BalancedComponentCovariance.relative_covariance`

### OmittedSlopeDiagnosticSummary.lean

lem:omitted-slope-fit: the native complementary summary is exactly (I-R)y; coarsening E/H energies to their sum gives the original likelihood summary. Actual full and selected-factor orderings factor through this summary, with measurability from the fitted parameter rule. This supplies the fitting/ordering bridge for the native conditional law.

- `ResidualProcesses.OmittedSlopeDiagnosticSummary.coarsen_measurable`
- `ResidualProcesses.OmittedSlopeDiagnosticSummary.complementary_summary`
- `ResidualProcesses.OmittedSlopeDiagnosticSummary.likelihood_summary`
- `ResidualProcesses.OmittedSlopeDiagnosticSummary.ordering_summary`
- `ResidualProcesses.OmittedSlopeDiagnosticSummary.ordering_measurable`

### GaussianProjectedDirections.lean

lem:omitted-slope-fit, displayed SD representation: the two-sphere kernel equals the normalized E/H projections of one fresh original standard Gaussian vector. The native Gaussian covariance, joint independent sphere law, nonzero normalization and kernel equality are derived; no fresh direction law is postulated.

- `ResidualProcesses.GaussianProjectedDirections.direction_measurable`
- `ResidualProcesses.GaussianProjectedDirections.direction_identity`
- `ResidualProcesses.GaussianProjectedDirections.normal_covariance`
- `ResidualProcesses.GaussianProjectedDirections.fresh_sphere_law`
- `ResidualProcesses.GaussianProjectedDirections.mark_kernel_gaussian`
- `ResidualProcesses.GaussianProjectedDirections.fresh_marks_measurable`
- `ResidualProcesses.GaussianProjectedDirections.kernel_identity`

### OmittedSlopeDiagnosticLaw.lean

lem:omitted-slope-fit, original-diagnostic conditional-law assertion: native original Gaussian sampling and a measurable likelihood-summary scale with feasible fitted relative covariance give the exact normalized fresh-Gaussian conditional O kernel. Native geometry, primary/reference matrices, likelihood-summary coarsening and Gaussian direction simulation are connected; this is not an asymptotic power/calibration theorem.

- `ResidualProcesses.OmittedSlopeDiagnosticLaw.conditional_kernel`

### OmittedSlopeFit.lean

lem:omitted-slope-fit: joint estimator assembly derives moving pseudo-noise, every original intercept variance, exact OLS equality and both coefficient consistencies from one original Gaussian model and actual global ML/REML objectives. The second assembly uses the actual native fitted relative component covariance and square-root fitted noise to derive the displayed original O conditional kernel and R*xi reference. Native energy laws/independence are in OmittedSlopeSampling; eventual positive E/H dimensions are in OmittedSlopeConditional. Likelihood-summary selection and its measurability remain explicit, as in the manuscript. This does not prove thm:omitted-slope-diagnostics or any power/calibration conclusion.

- `ResidualProcesses.OmittedSlopeFit.estimator_consistency`
- `ResidualProcesses.OmittedSlopeFit.conditional_diagnostic`

### Omitted-slope conservatism: deterministic within-test scale rank

`thm:omitted-slope-diagnostics`, assertion 3: shrinking only the primary
statistics cannot reduce its symmetric scale-selection p-value. The proof
allows ties and every finite B, and transfers the iid reference upper bound
to a coordinatewise smaller coupled primary. This is a finite-rank component,
not the omitted-slope radial replacement or its final power theorem.

- `ResidualProcesses.ScaleRankMonotonicity.primary_marginal`.
- `ResidualProcesses.ScaleRankMonotonicity.reference_marginal`.
- `ResidualProcesses.ScaleRankMonotonicity.score_le`.
- `ResidualProcesses.ScaleRankMonotonicity.score_bounds`.
- `ResidualProcesses.ScaleRankMonotonicity.rank_mono`.
- `ResidualProcesses.ScaleRankMonotonicity.array_rejection_subset`.
- `ResidualProcesses.ScaleRankMonotonicity.conservative_product`.

### ScaleRankPower

`thm:omitted-slope-diagnostics`, assertion 2: exact minimum-rank count bound,
fixed-B minimal-rank power and arbitrary-growing-B nonrejection bound and
consistency. These results derive rank power from divergence of the actual
primary statistics and tightness of reference marginals; those model-specific
hypotheses are not yet supplied by the final omitted-slope grid argument.
No independence is imposed for the generic bounds; scale columns are one GOF test.

- `ResidualProcesses.ScaleRankPower.low_score_count`.
- `ResidualProcesses.ScaleRankPower.rank_le_marginal`.
- `ResidualProcesses.ScaleRankPower.primary_count`.
- `ResidualProcesses.ScaleRankPower.rank_cutoff`.
- `ResidualProcesses.ScaleRankPower.nonrejection_bound`.
- `ResidualProcesses.ScaleRankPower.dominant_rank_one`.
- `ResidualProcesses.ScaleRankPower.fixed_failure_bound`.
- `ResidualProcesses.ScaleRankPower.fixed_power`.
- `ResidualProcesses.ScaleRankPower.growing_power`.

### OmittedSlopeContrast

`thm:omitted-slope-diagnostics`, F numerator: the original repeated quadratic
contrast is orthogonal to all group slopes, lies in H, has norm squared 2n,
annihilates the original fixed mean and has exact unnormalised and normalised
Gaussian laws from the original sampling covariance. The actual F grid-rank
identity and asymptotic fitted-scale transfer are separate obligations.

- `ResidualProcesses.OmittedSlopeContrast.slope_orthogonal`.
- `ResidualProcesses.OmittedSlopeContrast.slope_projection_zero`.
- `ResidualProcesses.OmittedSlopeContrast.H_fixes`.
- `ResidualProcesses.OmittedSlopeContrast.E_annihilates`.
- `ResidualProcesses.OmittedSlopeContrast.covariance_action`.
- `ResidualProcesses.OmittedSlopeContrast.energy`.
- `ResidualProcesses.OmittedSlopeContrast.mean_zero`.
- `ResidualProcesses.OmittedSlopeContrast.numerator_law`.
- `ResidualProcesses.OmittedSlopeContrast.normalized_numerator_law`.

### PositiveRootActions

`thm:omitted-slope-diagnostics` and boundary F algebra: principal-root and
inverse-root eigenmatrix actions, commutation, symmetry and the actual GLS=OLS
invariant diagnostic identities. These finite matrix results alone do not
prove a covariance-rate or power theorem.

- `ResidualProcesses.PositiveRootActions.sqrt_action`.
- `ResidualProcesses.PositiveRootActions.inverse_sqrt_action`.
- `ResidualProcesses.PositiveRootActions.inverse_sqrt_commutes`.
- `ResidualProcesses.PositiveRootActions.inverse_sqrt_symmetric`.
- `ResidualProcesses.PositiveRootActions.covariance_commutes_of_ols`.
- `ResidualProcesses.PositiveRootActions.symmetric_diagnostic`.

### OmittedSlopeFMatrix: actual fitted principal-root F grid reduction

`thm:omitted-slope-diagnostics`, F assertion: native feasible covariance
positivity, symmetric actual F primary matrix, fixed-column annihilation,
quadratic contrast eigen-action, and exact primary/reference row identities
for any function of the repeated profiles. The profile coefficient is
(f(-1)-2f(0)+f(1))/6; primary and fresh-reference rows have precisely the
fitted-noise denominator difference. Grid-statistic multiplier positivity
and asymptotic scalar ranks are not supplied by these matrix identities.

- `ResidualProcesses.OmittedSlopeFMatrix.working_positive`.
- `ResidualProcesses.OmittedSlopeFMatrix.primary_properties`.
- `ResidualProcesses.OmittedSlopeFMatrix.working_action`.
- `ResidualProcesses.OmittedSlopeFMatrix.primary_contrast`.
- `ResidualProcesses.OmittedSlopeFMatrix.profile_decomposition`.
- `ResidualProcesses.OmittedSlopeFMatrix.weight_decomposition`.
- `ResidualProcesses.OmittedSlopeFMatrix.primary_weight_row`.
- `ResidualProcesses.OmittedSlopeFMatrix.reference_weight_row`.

### ScalarGridRanks

Absolute homogeneity and positive-multiplier rank reduction for the actual
finite-grid KS/root-CvM functionals, including exact within-test scale ranks
and ties. This does not assume asymptotic independence.

- `ResidualProcesses.ScalarGridRanks.statistic_smul`.
- `ResidualProcesses.ScalarGridRanks.statistic_positive`.
- `ResidualProcesses.ScalarGridRanks.marginal_rank`.
- `ResidualProcesses.ScalarGridRanks.scale_rank`.
- `ResidualProcesses.ScalarGridRanks.grid_scale_rank`.

### OmittedSlopeFWeights

`thm:omitted-slope-diagnostics`, F assertion: the original repeated grid
contains a centre profile, whose quintic coefficient is negative for every
positive finite scale and whose closed-indicator coefficient is -1/6 when
the fitted slope is nonzero. Every retained smoothing column has a nonzero
grid coefficient. The arbitrary fitted intercept cancels exactly. The
nonzero fitted-slope probability and final asymptotic ranks remain separate.

- `ResidualProcesses.OmittedSlopeFWeights.smooth_center`.
- `ResidualProcesses.OmittedSlopeFWeights.indicator_center`.
- `ResidualProcesses.OmittedSlopeFWeights.center_present`.
- `ResidualProcesses.OmittedSlopeFWeights.grid_nonzero`.
- `ResidualProcesses.OmittedSlopeFWeights.fitted_threshold_coefficient`.

### OmittedSlopeFRanks

`thm:omitted-slope-diagnostics`, F finite-array assertion: the actual
absolute-covariance principal-root grid process factors exactly, and its
KS/root-CvM smoothing/indicator scale rank equals the rank of the normalized
absolute quadratic contrast. The fresh covariance Gaussian reference scalar
cancels the fitted covariance exactly. The finite pointwise theorem requires
a nonzero fitted slope; the following original-model law discharges that
condition almost surely. The final asymptotic fitted-scale/power transfer is
not asserted here.

- `ResidualProcesses.OmittedSlopeFRanks.grid_factorization`.
- `ResidualProcesses.OmittedSlopeFRanks.normalizing_rank`.
- `ResidualProcesses.OmittedSlopeFRanks.scalar_rank`.
- `ResidualProcesses.OmittedSlopeFRanks.reference_scalar`.

### OmittedSlopeFittedSlope

`thm:omitted-slope-diagnostics`, F exceptional-fit condition: exact native
OLS slope-error and feasible fitted-GLS slope laws are derived from the
original Gaussian covariance, including every data-dependent feasible fit.
Positive observation noise makes the actual fitted slope nonzero almost
surely even when its true value is zero. This law is separate from the
misspecified noise-estimator consistency and scalar asymptotic rank limits.

- `ResidualProcesses.OmittedSlopeFittedSlope.error_law`.
- `ResidualProcesses.OmittedSlopeFittedSlope.fitted_law`.
- `ResidualProcesses.OmittedSlopeFittedSlope.nonzero_ae`.

### OmittedSlopeFAssembly: original-model finite-array F assertion

`thm:omitted-slope-diagnostics`, exact F rank assertion: `actual_rank_ae`
assembles the actual original Gaussian sample, feasible fitted covariance,
actual GLS coefficients, repeated observation grid, KS/root-CvM statistic,
finite smoothing/indicator collection and covariance-generated reference
array. It derives the nonzero fitted-slope event almost surely and proves
the displayed normalized scalar contrast ranks, even for zero true slope.
`standard_reference` identifies the normalized fresh standard-Gaussian
contrast law as N(0,1). The subsequent asymptotic variance-ratio and fixed/growing-B F assertions
are assembled in the later modules mapped below. This is not a
complete verification of the entire omitted-slope diagnostics theorem.

- `ResidualProcesses.OmittedSlopeFAssembly.standard_reference`.
- `ResidualProcesses.OmittedSlopeFAssembly.actual_rank_ae`.

### ScalarVarianceReplacement: scalar F variance and rank verification

`thm:omitted-slope-diagnostics`, scalar probability step: identically distributed triangular numerators are bounded; convergence of the fitted noise scale gives a small quotient-replacement error without independence. An explicit Gaussian absolute-value interval bound gives uniform absolute-statistic cdf convergence to the derived variance ratio. This generic module does not assume the cdf conclusion.

- `ResidualProcesses.ScalarVarianceReplacement.same_law_bounded`.
- `ResidualProcesses.ScalarVarianceReplacement.quotient_small`.
- `ResidualProcesses.ScalarVarianceReplacement.absolute_band`.
- `ResidualProcesses.ScalarVarianceReplacement.absolute_cdf`.
- `ResidualProcesses.ScalarVarianceReplacement.gaussian_quotient_cdf`.

### OmittedSlopeFVariance: scalar F variance and rank verification

`thm:omitted-slope-diagnostics`, actual F variance assertion: original Gaussian sampling and actual global ML/REML objective comparisons imply uniform cdf convergence of the absolute normalized quadratic contrast to the absolute N(0, t/(t+2*tau0/3)) law when the omitted-slope variance tends to tau0. It assembles the fitted variance limit and exact numerator law and does not assume their independence. The signed weak-limit notation is not the conclusion here; the proved uniform absolute cdf statement is the one needed for rank probabilities.

- `ResidualProcesses.OmittedSlopeFVariance.actual_cdf`.

### GaussianRankVariance: scalar F variance and rank verification

`thm:omitted-slope-diagnostics`, scalar-reference probability ingredients: primary-law replacement is bounded by its uniform cdf error independently of B; this gives approximation for arbitrary B_n. Nondegenerate absolute Gaussian laws are atomless. The exact finite-B rejection probability is the binomial-tail integral, including the plus-one count and closed-tail tie convention. The final original-model rank wrapper and growing-B Gaussian-quantile evaluation are assembled in the later modules mapped below.

- `ResidualProcesses.GaussianRankVariance.replacement`.
- `ResidualProcesses.GaussianRankVariance.varying_reference`.
- `ResidualProcesses.GaussianRankVariance.absolute_atomless`.
- `ResidualProcesses.GaussianRankVariance.binomial_probability`.

### ScalarReferenceLaw: scalar F variance and rank verification

`thm:omitted-slope-diagnostics`, reference-vector transport: the original primary law augmented with independent reference vectors pushes forward to the product of the scalar laws, and its actual plus-one rejection probability has the exact scalar product form. Reference laws and primary measurability are explicit premises at this generic stage.

- `ResidualProcesses.ScalarReferenceLaw.product_draw`.
- `ResidualProcesses.ScalarReferenceLaw.rank_probability`.

### OmittedSlopeFRankLaw: scalar F variance and rank verification

`thm:omitted-slope-diagnostics`, native finite-B F probability: the original sample with actual feasible covariance/GLS fitting, observed grid, retained smoothing/indicator scale columns and independent standard-Gaussian observation-vector draws has exactly the scalar rank-experiment rejection probability. Its reference law and almost-sure nonzero fitted slope are derived. A measurable fitted noise variance suffices; the original Gaussian observation vector may only be a.e. measurable. The normal-rank power limits are separate.

- `ResidualProcesses.OmittedSlopeFRankLaw.probability`.

### OmittedSlopeFRankLimit: native F probability limits

`thm:omitted-slope-diagnostics`, finite-reference F power formula:
the original sample and actual ML/REML fitted-grid statistic, with its
Gaussian observation-vector references, has rejection probability differing
by o(1) from the stated scalar variance-ratio experiment, uniformly for any
sequence of B and interior integer cutoffs. The fixed-B native limit is
assembled as the exact Gaussian binomial-tail integral. The reference-count
sequence has no sample-size rate restriction. The normal-quantile evaluation for growing B in (SF) is assembled in
`OmittedSlopeFGrowing` below. The separate O/O_R/O_C local/power assertions
remain open. This is not complete verification of the whole diagnostics theorem.

- OmittedSlopeFRankLimit.actual_probability (companion paper).
- OmittedSlopeFRankLimit.fixed_reference_limit (companion paper).

### BinomialRankLimit

`thm:omitted-slope-diagnostics`, growing-reference F probability ingredients: independent infinite-product samples give the strong law for hit fractions, with the actual plus-one convention and finite-prefix product law. The natural-floor binomial rejection function converges away from its boundary. Integration gives the strict-tail rejection probability under an explicitly stated zero-boundary-mass condition, discharged for the Gaussian laws below. No empirical-cdf limit is assumed.

- `ResidualProcesses.BinomialRankLimit.hit_mean`.
- `ResidualProcesses.BinomialRankLimit.plus_one_limit`.
- `ResidualProcesses.BinomialRankLimit.prefix_law`.
- `ResidualProcesses.BinomialRankLimit.binomial_limit`.
- `ResidualProcesses.BinomialRankLimit.integrated_limit`.

### GaussianAbsoluteTail

`thm:omitted-slope-diagnostics`, evaluation of (SF): Gaussian symmetry and scaling derive the absolute tail, positive standard-normal cutoff, singleton boundary and its zero Gaussian mass. The ideal rejection probability and the variance-ratio-to-inflation cutoff identity are proved. Quantile q is characterised by its cdf equation, not by an imported numerical inverse.

- `ResidualProcesses.GaussianAbsoluteTail.open_tail`.
- `ResidualProcesses.GaussianAbsoluteTail.closed_tail`.
- `ResidualProcesses.GaussianAbsoluteTail.nonpositive_tail`.
- `ResidualProcesses.GaussianAbsoluteTail.quantile`.
- `ResidualProcesses.GaussianAbsoluteTail.tail_lt`.
- `ResidualProcesses.GaussianAbsoluteTail.tail_eq`.
- `ResidualProcesses.GaussianAbsoluteTail.boundary_null`.
- `ResidualProcesses.GaussianAbsoluteTail.ideal_probability`.
- `ResidualProcesses.GaussianAbsoluteTail.standardized_cdf`.
- `ResidualProcesses.GaussianAbsoluteTail.variance_ratio_cutoff`.

### GaussianRankLimit

`thm:omitted-slope-diagnostics`, scalar growing-B F experiment: for every diverging reference sequence, the actual plus-one/floor rank rejection converges to the two-sided standard-normal tail at q/sqrt(v). Variance at most one gives the conservative bound. This module alone is a scalar-law result; the next native wrapper discharges its sampling and estimation requirements.

- `ResidualProcesses.GaussianRankLimit.growing`.
- `ResidualProcesses.GaussianRankLimit.conservative`.

### OmittedSlopeFGrowing

`thm:omitted-slope-diagnostics`, complete native growing-B F assertion (SF): original centered Gaussian observations with the stated omitted-slope covariance, bounded slope-variance sequence converging to tau0, diverging group counts and actual feasible global ML/REML objective comparisons imply the rejection-probability limit 2[1-Phi(q*sqrt(1+(2/3)*tau0/t))] and its bound by alpha. It uses the actual fitted GLS/grid statistic, covariance-generated reference vectors, KS/root-CvM and finite smoothing/indicator scale columns. The cutoff is the implemented floor(alpha*(B+1)); B may diverge at any rate. The fitted noise is measurable and scales positive; the almost-sure nonzero fitted slope is derived even when its true value is zero. This completes the retained F rank-probability assertions, not the separate O/O_R/O_C local/power assertions or the whole diagnostics theorem.

- OmittedSlopeFGrowing.growing_reference_limit (companion paper).

### OmittedSlopeRadialLimits

`thm:omitted-slope-diagnostics`, native observed two-block radius factors: relative fitted-noise convergence about a moving target is derived from a lower bound and absolute fit error. `actual_radii` starts from original Gaussian observations and actual global ML/REML objective comparisons and proves both E/H observed radius factors divided by their displayed moving targets converge to one. Growing dimensions, their Gaussian laws and noise consistency are derived; finite initial zero dimensions and unbounded slope-block eigenvalues are allowed. This alone is not process/rank calibration or power.


### OmittedSlopeInvariantWeights

`thm:omitted-slope-diagnostics`, exact O_R and fitted-zero geometry: native group-slope scores, projection annihilation and process cancellation are derived for weights independent of the omitted factor. The actual GLS-plus-selected-BLUP formula supplies this independence when the selected covariance omits that factor row block. Arbitrary scalar weight transforms cover smoothing and closed indicators at each realised threshold/scale. An actual zero fitted component gives zero relative-covariance rows, hence the same annihilation for the full O ordering. These deterministic identities do not themselves imply rejection-probability bounds.


### OmittedSlopeZeroComponent

`thm:omitted-slope-diagnostics`, actual fitted-zero assertion: when an original intercept variance is zero and the omitted-slope variance tends to a strictly positive limit, the probability that its fitted variance is nonzero tends to zero for actual feasible global ML/REML fits. Original factor Gaussian energies and inflated-noise convergence are derived and joined to native likelihood coordinate bounds. This proves the exact boundary event, stronger than variance-estimator convergence to zero; it does not itself prove O/O_C conservatism.


### OmittedSlopeHDesign

`thm:omitted-slope-diagnostics`, Native H is derived as the residual projector of the actual stacked intercept and omitted-slope design. An explicit row equivalence transports its affine columns, fitted cell signals, observation count and quadratic variance to the observed-grid proof. Smoothed and closed-indicator grid bounds then follow from good-cell mass. The random fitted-ordering good-cell premises are not discharged by this deterministic module.


### OmittedSlopeEVariance

`thm:omitted-slope-diagnostics`, The exact finite identity (SG) is derived on the original observation rows. The omitted-slope quadratic form is the centered group-score sum of squares; its normalization is the empirical variance of group-average profile scores divided by kappa=2/3. Actual three-profile scores reduce to the positive-minus-negative endpoint transforms. No asymptotic positivity or empirical-process convergence is assumed proved here.


## Theory completion (10 October 2026)

The following assemblies close obligations that were previously written
proofs only. Each list makes every theorem name part of the map audit.

### OrthogonalFixedCalibration.lean

`cor:orthogonal-fixed`: for a fixed design whose columns, after a nonsingular
coordinate change, split as `[Z H, X_W]` with `Zᵀ X_W = 0`, the actual fitted
O diagnostic matrix equals the pure-error projection `R` for every feasible
covariance (`O_eq_noise`); hence the fitted offset `c_O` and the extra
secondary covariance `Σ_O - R` vanish identically. `orthogonal_O_calibration`
instantiates `mlreml_general_calibration` with both (GC) premises discharged,
leaving only (PN). Non-Gaussian finite-covariance random effects are allowed.

- `ResidualProcesses.OrthogonalFixedCalibration.covariance_fixes_orthogonal`
- `ResidualProcesses.OrthogonalFixedCalibration.inverse_fixes_orthogonal`
- `ResidualProcesses.OrthogonalFixedCalibration.normal_equation`
- `ResidualProcesses.OrthogonalFixedCalibration.residual_annihilates_design`
- `ResidualProcesses.OrthogonalFixedCalibration.orthogonal_rows`
- `ResidualProcesses.OrthogonalFixedCalibration.projection_design`
- `ResidualProcesses.OrthogonalFixedCalibration.projection_fixes_orthogonal`
- `ResidualProcesses.OrthogonalFixedCalibration.O_annihilates_random`
- `ResidualProcesses.OrthogonalFixedCalibration.O_eq_noise`
- `ResidualProcesses.OrthogonalFixedCalibration.O_offset_zero`
- `ResidualProcesses.OrthogonalFixedCalibration.O_secondary_eq_noise`
- `ResidualProcesses.OrthogonalFixedCalibration.O_extra_zero`
- `ResidualProcesses.OrthogonalFixedCalibration.orthogonal_O_calibration`

### DesignReparametrization.lean

Invariance of the GLS residual operator, combined projections, likelihood
summary, fitted F/O diagnostics and secondary matrices under `X ↦ X T` for
invertible `T` ("after a nonsingular change of fixed-effect coordinates").

- `ResidualProcesses.DesignReparametrization.reparam_injective`
- `ResidualProcesses.DesignReparametrization.estimator_reparam`
- `ResidualProcesses.DesignReparametrization.residual_reparam`
- `ResidualProcesses.DesignReparametrization.noise_reparam`
- `ResidualProcesses.DesignReparametrization.mean_reparam`
- `ResidualProcesses.DesignReparametrization.summary_reparam`
- `ResidualProcesses.DesignReparametrization.diagnosticO_reparam`
- `ResidualProcesses.DesignReparametrization.diagnosticF_reparam`
- `ResidualProcesses.DesignReparametrization.fittedDiagnostics_reparam`
- `ResidualProcesses.DesignReparametrization.fittedSecondary_reparam`

### ContainedCalibration.lean

`thm:projected-calibration` (main Theorem 1) stated explicitly for an arbitrary
contained fixed design `X = Z H`: `contained_O_calibration` derives it from the
general assembly with both (GC) premises discharged by the containment
identities, leaving (PN). `cor:projected-layouts`: `projected_layouts` derives
the rank and trace hypotheses from total coefficient count `q_n = o(n)`, a
Loewner bound on the true random-coefficient covariance (equivalent to bounded
level-covariance operator norms for the block-diagonal multilevel covariance)
and bounded average squared random covariates (`trace_le_of_le`).

- `ResidualProcesses.ContainedCalibration.contained_O_calibration`
- `ResidualProcesses.ContainedCalibration.trace_le_of_le`
- `ResidualProcesses.ContainedCalibration.projected_layouts`

### DeterminantMonotone.lean

Loewner monotonicity of the determinant and the compression inequality
`log det(I + EᵀAE/t) ≤ log det(I + A/t)` for orthonormal `E` (used for REML in
`lem:working-noise`).

- `ResidualProcesses.DeterminantMonotone.det_le_one_of_le_one`
- `ResidualProcesses.DeterminantMonotone.det_le_det`
- `ResidualProcesses.DeterminantMonotone.det_one_add_compression`
- `ResidualProcesses.DeterminantMonotone.logdet_compression`

### WorkingNoiseConsistency.lean

`lem:working-noise`: approximate-global ML and orthonormal-contrast REML noise
consistency (and full realised-mean prediction consistency) when the working
family contains a candidate `σ² I + Z G* Zᵀ` with condition (WC). The true
covariance need not be in the family; `v = Z b` need not be centred. The Lean
proof does not use independence of `v` and the errors (the written proof
states it but does not need it); square integrability of `v` is assumed,
which (WC) implies. `working_noise` is the final form without finite-sample
rank restrictions.

- `ResidualProcesses.WorkingNoiseConsistency.quadratic_add_le`
- `ResidualProcesses.WorkingNoiseConsistency.inverse_quadratic_le`
- `ResidualProcesses.WorkingNoiseConsistency.working_candidate_bound`
- `ResidualProcesses.WorkingNoiseConsistency.projected_energy_mean`
- `ResidualProcesses.WorkingNoiseConsistency.sqNorm_integrable`
- `ResidualProcesses.WorkingNoiseConsistency.working_candidate_small`
- `ResidualProcesses.WorkingNoiseConsistency.ml_working_noise`
- `ResidualProcesses.WorkingNoiseConsistency.reml_working_noise`
- `ResidualProcesses.WorkingNoiseConsistency.working_noise`

### InternalBlindness.lean

`cor:internal-blindness`, (PN) version: under (WC), measurable summary
selection and the contained/orthogonal fixed design, the actual O tests are
calibrated for ANY square-integrable random-design component independent of
the Gaussian errors, even when it violates the fitted covariance restrictions.

- `ResidualProcesses.InternalBlindness.internal_O_blindness`

### ConditionalSizeBound.lean

`prop:conditional-size-bound`: for the observed data, the conditional
rejection probability of the existing single-column plus-one test (actual
conditional primary law, iid actual Gaussian secondary references) differs
from `k/(B+1)` by at most `τ(η) + ω(η)` for every `η > 0` and every `B`
(`actual_conditional_size_bound`), via the cdf distance (`size_bound`,
`cdf_coupling_bound`, using `SingleRankReplacement.rank_replacement_bound`).
A secondary statistic that is not identically zero is atomless
(`reference_atomless`). The exact rotation alternative is
`SphericalCalibration` (`prop:projected-sphere`).

- ConditionalSizeBound.cdf_coupling_bound (companion paper)
- ConditionalSizeBound.size_bound (companion paper)
- ConditionalSizeBound.reference_atomless (companion paper)
- ConditionalSizeBound.actual_conditional_size_bound (companion paper)

### ProjectionExtensions.lean

`prop:projection-extensions`: weights in `col(Z)` give identically zero
projected paths for every estimate and outcome; under Gaussian errors the
oracle projected marks are independent of the oracle orderings for any
independent random-effect distribution when `H_S P = 0`.


### Previously completed but not marked

`lem:component-prediction` is complete: exact centring
(`ComponentRecovery.gls_blup_centered`), the finite `(L+1)/κ` bound
(`ComponentRecovery.gls_component_recovery`), primitive ML/REML subset
consistency under (DS) (`MLREMLComponentPrediction.partial_prediction`) and
all three (DS) sufficient conditions (`BalancedDesign.complete_crossing_stability`,
`ConnectedDesign.uniform_connected_stability`,
`GraphStability.two_way_spectral_stability`). `cor:unbalanced-intercept-O` is
`MLREMLInterceptFullCalibration.intercept_full_calibration`.

### OracleRankTransfer (six modules)

`thm:covariance-rate-F`, rank step: abstract oracle-coupling rank transfer.
When only an oracle version of the primary/reference experiment is
conditionally exchangeable (the actual references are drawn conditionally on
the full data, whose fitted covariance depends on the primary's randomness),
couplings of the actual primary (in probability) and of the actual references
(in conditional probability) to the oracle, uniform anti-concentration of the
oracle reference marginals and vanishing oracle atoms give the fixed-B tie
interval, the exact single-column limit and the exact growing-B level for the
actual experiment `P n ⊗ ν_n^B`, with no relation between B and n. The
growing-B proof counts changed comparisons (Markov), not empirical-cdf rates.
`OracleRankTransferKernel.oracle_rank_valid` restates it in the
`ScaleUnconditionalCalibration.RankValid` form.


### RootStability* and OrderStatisticLipschitz

`lem:relative-root-stability` and the deterministic matrix steps of
`lem:uniform-F-replacement` and `thm:relative-boundary-F`. With
C(H) = C₀^{1/2}(I+H)C₀^{1/2}, J(H) = C(H)^{-1/2}C₀^{1/2}, E(H) = C₀^{1/2}C(H)⁻¹C₀^{1/2}:
`rootRatio_lipschitz` ‖J(H) − J(K)‖ ≤ 8(1 + log(b/c))‖H − K‖ for c ≤ C₀ ≤ b,
‖H‖,‖K‖ ≤ 1/2 (resolvent route via the scalar integral representation
`integral_resolvent`, no matrix Bochner integrals, no differentiation);
`invRatio_eq`, `invRatio_lipschitz` (E(H) = (I+H)⁻¹, constant 4); J(0) = E(0) = I;
commuting case `rootRatio_lipschitz_commute` (constant √2, no logarithm);
parameter version `lmm_relative_increment`, `lmm_root_stability`,
`lmm_root_stability_log` (tr C₀ ≤ κn gives the ℓ_n = log(en) form) for the
paper's family t I + Σ_l Z_l(I⊗Γ_l)Z_lᵀ with interior truth; projections
`projC_eq_colProj`, `proj_bounds_log`, `proj_size_log`, `projJ_lipschitz`,
commuting `proj_bounds_commute`; GLS `gls_identity`
(I₀^{1/2}(β̂(H) − β̃) = (U₀ᵀE(H)U₀)⁻¹U₀ᵀ(E(H) − I)Π₀ξ), `glsMat_norm_le`, `glsMat_lipschitz`;
residual representation `residual_representation_rel` (C^{-1/2}(y − Xβ̂_C) = Π(H)J(H)ξ);
dimension bound `relErr_lmm_finrank`. `OrderStatisticLipschitz`: sorted values,
implemented quantiles and the implemented central range are Lipschitz in the
sup norm (used for fitted versus oracle relative scales).

- RootStability.vnorm_sq (companion paper)
- RootStability.vnorm_nonneg (companion paper)
- RootStability.dot_self_nonneg (companion paper)
- RootStability.abs_dot_le (companion paper)
- RootStability.vnorm_mulVec_le (companion paper)
- RootStability.opNorm_le_of_vnorm (companion paper)
- RootStability.le_of_sq_le_sq' (companion paper)
- RootStability.dot_mulVec_le (companion paper)
- RootStability.dot_transpose (companion paper)
- RootStability.opNorm_le_of_bilinear (companion paper)
- RootStability.quad_le_opNorm (companion paper)
- RootStability.inv_bound (companion paper)
- RootStability.opNorm_inv_le (companion paper)
- RootStability.one_add_quad (companion paper)
- RootStability.one_add_quad_upper (companion paper)
- RootStability.one_add_isUnit (companion paper)
- RootStability.opNorm_one_add_inv_le (companion paper)
- RootStability.mat_inv_sub_inv (companion paper)
- RootStability.one_add_inv_quad (companion paper)
- RootStability.cfc_dot (companion paper)
- RootStability.dot_coords (companion paper)
- RootStability.dot_mulVec_self (companion paper)
- RootStability.quad_cfc_le (companion paper)
- RootStability.quad_cfc_ge (companion paper)
- RootStability.quad_cfc_mono (companion paper)
- RootStability.eigenvalue_mem (companion paper)
- RootStability.opNorm_le_of_quad (companion paper)
- RootStability.cfc_cont (companion paper)
- RootStability.cfc_mul' (companion paper)
- RootStability.mem_spectrum_iff (companion paper)
- RootStability.cfc_inv_of_ne (companion paper)
- RootStability.cfc_add_smul_one (companion paper)
- RootStability.resolvent_eq_cfc (companion paper)
- RootStability.inv_eq_cfc (companion paper)
- RootStability.sqrt_eq_cfc (companion paper)
- RootStability.inv_sqrt_eq_cfc (companion paper)
- RootStability.arctan_primitive_hasDerivAt (companion paper)
- RootStability.integral_inv_add_sq (companion paper)
- RootStability.resolvent_dot (companion paper)
- RootStability.integral_resolvent (companion paper)
- RootStability.quad_of_le (companion paper)
- RootStability.quad_smul_one (companion paper)
- RootStability.posDef_of_ge (companion paper)
- RootStability.sqrt_symm (companion paper)
- RootStability.sqrt_isUnit (companion paper)
- RootStability.quad_sqrt (companion paper)
- RootStability.relCov_quad (companion paper)
- RootStability.relCov_isHermitian (companion paper)
- RootStability.relCov_lower (companion paper)
- RootStability.relCov_upper (companion paper)
- RootStability.relCov_posDef (companion paper)
- RootStability.relCov_zero (companion paper)
- RootStability.rootRatio_zero (companion paper)
- RootStability.invRatio_eq (companion paper)
- RootStability.invRatio_zero (companion paper)
- RootStability.rootRatio_gram (companion paper)
- RootStability.resolvent_sub (companion paper)
- RootStability.shift_isUnit (companion paper)
- RootStability.relCov_sub (companion paper)
- RootStability.resolvent_symm (companion paper)
- RootStability.resolvent_sandwich (companion paper)
- RootStability.relCov_eigen (companion paper)
- RootStability.sandwich_le_inv (companion paper)
- RootStability.integrand_bound (companion paper)
- RootStability.sandwich_le_small (companion paper)
- RootStability.sandwich_le_large (companion paper)
- RootStability.integral_Ioc_inv_add (companion paper)
- RootStability.integral_Ioi_inv_sq (companion paper)
- RootStability.rootRatio_bilinear (companion paper)
- RootStability.constant_simplify (companion paper)
- RootStability.rootRatio_lipschitz' (companion paper)
- RootStability.rootRatio_lipschitz (companion paper)
- RootStability.invRatio_lipschitz (companion paper)
- RootStability.invRatio_sub_one (companion paper)
- RootStability.rootRatio_sq (companion paper)
- RootStability.rootRatio_norm_le (companion paper)
- RootStability.rootRatio_lower (companion paper)
- RootStability.sqrt_commute (companion paper)
- RootStability.one_add_posDef (companion paper)
- RootStability.sqrt_one_add_quad (companion paper)
- RootStability.rootRatio_of_commute (companion paper)
- RootStability.rootRatio_lipschitz_commute (companion paper)
- RootStability.relCov_relErr (companion paper)
- RootStability.relErr_sub (companion paper)
- RootStability.relErr_isHermitian (companion paper)
- RootStability.relErr_self (companion paper)
- RootStability.root_stability_absolute (companion paper)
- RootStability.absolute_comparable (companion paper)
- RootStability.inv_commute_of_commute (companion paper)
- RootStability.relErr_commute (companion paper)
- RootStability.root_stability_absolute_commute (companion paper)

### GaussianDudleyNets, GaussianDudley, WeightCovering, UniformReplacement

`lem:uniform-F-replacement`, all three displays, in tail form uniformly in n
(the written lemma states expectation bounds; every o_p conclusion used by
`thm:covariance-rate-F` follows from the tail form). Dimension-free Dudley
bounds for Gaussian linear processes from polynomial covering numbers
(`sup_tail_of_covering`, `product_sup_tail`, `lipschitz_sup_tail`); volumetric
nets in any norm on a d-dimensional parameter space (`card_le_of_separated_closedBall`,
`exists_net_closedBall_of_finrank_le`), as required by `thm:relative-boundary-F`;
covering numbers of the whole weight class `𝒲_n = {s_λ(Xγ,t)}` (all γ, t,
0 < λ ≤ ∞) uniform in n and the design, via discretised subgraphs, halfspace
traces (Sauer–Shelah, `HalfspacePatterns`) and Dudley's sampling argument
(`separated_card_le`, `exists_weight_net`); display 1 `uniform_weight_replacement`
(sup over θ and all of 𝒲_n of |wᵀM_θξ|/√n ≤ Kε with probability ≥ 1−η, M_θ any
matrix family with ‖M_θ‖_op ≤ ε and L-Lipschitz, La ≤ κε), display 2
`uniform_gls_replacement`, display 3 `weight_equicontinuity` with modulus
`equiModulus` ≤ C_η δ√log(e/δ); o_p corollaries for triangular arrays. The
matrix bounds for M_θ = Π_θJ_θ − Π₀ and the GLS identity are inputs here and are
proved in `RootStability*`.


### BoundedGrid* and BalancedProfile* (eleven modules)

`lem:bounded-grid-radial`: `BoundedGridCalibration.bounded_grid_scale_calibration`
(general fitted setting, noise consistency as input) and
`BoundedGridMLREML.mlreml_bounded_grid_calibration` (actual approximate-global
ML/REML, noise consistency derived): when the fitted offset and extra secondary
covariance vanish on the grid weights, each column has at most H distinct grid
weights and degenerate columns have vanishing probability, the conditional
kernel identity and both RankValid conclusions hold with NO lower bound on the
grid variance. Ranks are invariant under per-column positive rescaling
(`rank_valid_of_scaled`); the normalised statistics have uniform
anti-concentration (reindexing onto ≤ H classes) and atomless laws; the radial
coupling error is (ratio − 1)·T_norm. The paper's premises r_n → ∞, d_n → 1
are derived from rank(Z) = o(n) and noise consistency.
`cor:balanced-random-coefficients` = main `cor:profile-main`:
`BalancedProfileCorollary.balanced_random_coefficients` on the native complete
L-way crossed design X = 1_M ⊗ 1_s ⊗ B, Z_l = A_l ⊗ 1_s ⊗ B (B fixed h×p,
injective, distinct rows, h > p), non-Gaussian random coefficients with
covariance I ⊗ Γ_l (uncorrelated groups), bounded Γ_l, p Σ_l m_l = o(n),
approximate-global ML/REML over the structured family with measurable
selection; F diagnostics with fixed, relative and indicator columns and the
symmetric min-p rule. All design identities (col X invariance, GLS = OLS,
Σ_F = I − Π_X, zero offset/extra variance on profile weights, ≤ h grid
weights), almost-sure distinct fitted profile values and the triangular
threshold argument are derived. `BalancedProfileCalibration.profile_F_calibration`
is the abstract version with the two design identities as hypotheses.


### PartialGLS* and WithinDominance* (nine modules)

`prop:partial-gls`: `PartialGLS.partial_gls_correction` proves, for every
feasible fitted covariance V̂ = I + ZĜZᵀ and fixed-design coordinates
X = [X_C, X_W]T with col(X_C) = col(X) ∩ col(Z) (`intersection_iff`: equivalent,
under full rank, to P X_C = 0 and P X_W injective), that A = UᵀU ≻ 0, 0 ⪯ K ⪯ QV̂⁻¹Q,
the actual GLS within-block coefficient is (A+B)⁻¹(Aβ̃_W + X_WᵀKy), the fitted
O offset is σ̂⁻¹U(β̃_W − β̂_W), Δ_O = Σ_O − R = U(A⁻¹ − (A+B)⁻¹)Uᵀ and
tr Δ_O ≤ tr(A^{-1/2}BA^{-1/2}) (= tr(A⁻¹B)). The coefficient formula is derived
from the actual normal equations rather than the profiled quadratic.
`cor:within-dominance`: `WithinDominance.within_dominance_GC` derives both (GC)
premises of `mlreml_general_calibration` for every O column from (WD) with the
literal restricted smallest eigenvalue ℓ̂_n, λ_min(A) ≥ c n and ‖X_W‖ ≤ C√n
(deterministic design: eventual bounds), non-Gaussian finite-covariance random
effects; `within_dominance_O_calibration` gives the calibration triple under (PN);
`rank_zero_O_calibration` covers rank(Z) = 0 without (WD). Every step of the
written proof is a separate theorem (`WithinDominanceSteps`). The orientation
paragraph (centred covariates, ‖QX_W‖ = O_p(√q_n), ℓ̂⁻¹ = O_p(q_n/n), q_n = o(n^{2/3}))
is `WithinDominanceOrientation.orientation_WD` (standalone, random covariates).


### NestedBlindness* (four modules)

`cor:internal-blindness`, bounded-grid alternative:
`NestedBlindnessInternal.internal_O_blindness_bounded_grid` (and the
coordinate-free `invariant_O_blindness_bounded_grid`) replace (PN) by the
nonzero bounded-grid condition of `lem:bounded-grid-radial`.
`cor:nested-blindness`, O part: `NestedBlindness.nested_O_blindness`
(working family containing σ²I + γZZᵀ, γ > 0) and
`nested_O_blindness_intercepts` (the literal intercept family tI + uZZᵀ):
fixed number of subject groups with three profiles each repeated s → ∞ times
(unequal replication allowed), arbitrary law of the subject effects with
bounded second moments independent of the Gaussian errors (e.g. omitted
shared cluster intercepts), approximate-global ML/REML with measurable
selection; O grid KS/root-CvM and the min-p rule over fixed, relative and
indicator columns are calibrated without (PN), β = 0 allowed. (WC) for the
isotropic candidate (`isotropic_candidate_wc`), the orthogonal split, the
a.s. nonzero fitted slope, the (1,−2,1) contrast giving R w ≠ 0
(`contrast_weight`, `noise_grid_ne_zero`) and ≤ 3m grid weights are derived.


### QuadraticAlternative* (eleven modules)

`prop:quadratic-alternative`: `QuadraticAlternative.Model.quadratic_alternative`
(with `quadratic_alternative_indicator` / `_quintic`): in the regression submodel
X_i ~ Unif[−1,1], Y = α + βX + γ(X² − 1/3) + ε, β > 0, γ ≠ 0, Gaussian errors,
fitted by Gaussian ML (`ml_optimal`), the F test is consistent for indicators and
every fixed quintic scale, for the ideal KS statistic, the grid KS statistic,
the raw-measure root CvM and the stored root sum of squares: the ideal
conditional p-value tends to zero and the plus-one Monte Carlo test rejects for
fixed B with α(B+1) ≥ 1 and for every B_n → ∞ (`MCConsistent`, conditional form
as in `Consistency.mc_pvalue_rejects`). `thm_power_indicator` / `thm_power_quintic`
derive the same through `thm:power` with (S0), (P0)–(P3) and (S1) discharged from
the sampling model. Pseudo-true coefficients, σ*² = σ² + 4γ²/45, the indicator
drift γ(z³ − z)/(6σ*), its convolution form, nonvanishing just below α + β,
uniform concentration, grid coverage and secondary tightness are separate theorems.


### OmittedSlopeO* (fifteen modules)

`thm:omitted-slope-diagnostics`, O-type assertions (the F assertions are mapped
above), for any finite set of ≥ 2 crossed intercept factors with the omitted
slope on factor l, O = all factors, O_R = factor sets without l, O_C = sets
containing l, grid KS or root CvM, closed indicator, implemented relative or
fixed quintic columns, single column or symmetric min-p:
exact conditional laws given ((I−R)y, S_E, S_H) of the actual statistics and
references (`OmittedSlopeOKernel.conditional_statistics`,
`OmittedSlopeONull.actual_conditional_laws`); (0) local coupling to
√(1+κc)Eξ + Hξ when rτ_n²/σ² → c and the exact comparison kernel K_R + κcK_E
(`local_coupling`, `local_kernel`); (1) null calibration when rτ_n² → 0, β ≠ 0
(`null_calibration`, conditional and unconditional RankValid); (3) the
conservative bound ⌊α(B+1)⌋/(B+1) (fixed B) and α (B → ∞) for O_R
(`OmittedSlopeOBound.conservative_OR`) and, when the column variance is zero and
τ_n² → τ² > 0, for O and O_C (`conservative_zero`; fitted column intercept
exactly zero w.p.→1); (2) consistency of O and O_C when v > 0 and rτ_n² → ∞,
fixed B with α ≥ 1/(B+1) and any B_n → ∞ (`OmittedSlopeOConsistency.consistency`,
`fixed_level_consistency`). The E-grid nondegeneracy is proved by a direct lower
bound in probability (exact (SG) identity `EVar_additive`, deterministic bound
`E_nondegenerate_det`, exact column-contrast law `contrast_law`, anti-concentration
of the fitted column centres) rather than by the uniform convergence of (SG)
sketched in the written proof.


### BoundaryF* and FixedRankGrid* (eighteen modules)

`cor:balanced-boundary-F`, F-calibration part, by a direct route (no VC
entropy, no logarithmic rate, no small-band or summary-selection condition):
in the balanced crossed and one-level random-intercept designs with orthogonal
fixed regressors every feasible covariance has the same eigenprojections and
preserves col X, so GLS = OLS (`BoundaryFAlgebra.gls_eq_ols`), the fitted F
ordering equals the oracle ordering exactly (`BoundaryFBalanced.ordering_oracle`),
the actual GLS-refitted secondary F matrix equals Π₀ (`secondaryF_eq`) and the
primary marks are Σ_k (λ_k0/λ̂_k)^{1/2}E_kΠ₀ξ (`primary_marks`, `marks_eq`).
`BoundaryFCrossed.crossed_calibration` / `one_level_calibration`: with (PN) on
the Π₀ grid, the actual F statistic vector disintegrates over the fitted ordering
with an explicit kernel, the observable reference kernel equals the actual
secondary law, and both RankValid conclusions hold (fixed, implemented relative
and indicator columns, KS or root CvM, min-p, fixed and growing B), with
consistency derived from the actual global ML/REML fits
(`BalancedCrossedConsistency`, `BalancedOneLevelConsistency`; zero components and
unrestricted relative growth allowed). `BoundaryFFinal.crossed_design_calibration`
/ `one_level_design_calibration` remove (PN): bounded rows, Gram ≥ cn, bounded
coefficients and component variances, and population predictions whose empirical
cdf converges pointwise to a continuous cdf with slope ≥ c on an interval
(uniform convergence derived, `BoundaryFDesignCDF.polya`).
`lem:fixed-rank-nondegeneracy`: `FixedRankGridIndicator.indicator_bounds` and
`FixedRankGridQuintic.quintic_bounds` (deterministic, any design of fitted rank
≤ p, explicit constants; quintic uniform over λ ∈ [λ₋,λ₊]),
`FixedRankGridProjection.indicator_projection` / `quintic_projection` (any
orthogonal projection Π with rank(1−Π) ≤ p), in-probability forms
`FixedRankGridProbability.indicator_condition` / `quintic_condition` /
`relative_condition`. The elimination argument for the quintic weights proceeds
in threshold order, as the formal proof makes explicit.


### CovarianceRateF* (eleven modules)

`thm:covariance-rate-F`, `thm:relative-boundary-F`, `cor:continuous-prediction-F`.
All calibration theorems conclude `OracleRankTransfer.ActualRankValid` for the
actual experiment (data ⊗ N(0,I_n)^B); `CovarianceRateF.rank_conclusions` unpacks it
into the fixed-B symmetric minimum-p bounds, the exact single-column limit and
P(p ≤ α) → α for every B_n → ∞ with no relation between B_n and n, and
`rank_valid_kernel_form` restates it as `ScaleUnconditionalCalibration.RankValid`.
Setting: y = Xβ + C₀^{1/2}ξ, c·I ⪯ C₀, tr C₀ ≤ κn, bounded rows, empirical Gram
≥ c_X n, measurable symmetric Ĉ with Ĉ − C₀ in a fixed subspace of dimension ≤ d,
implemented KS/root-CvM columns (indicator, implemented relative or fixed scales),
GLS-refitted pseudo-outcome references; relative columns need the central-range
condition and indicator columns (SB) on the oracle ordering Xβ̃; oracle grid
nondegeneracy (min_j v⁰_j)⁻¹ = O_p(1) with Π₀. `relative_boundary_calibration`
(S15: log(en)ρ̂_n →_p 0; no assumption on individual covariance components),
`relative_boundary_calibration_commute` (commuting family: ρ̂_n →_p 0),
`covariance_rate_calibration` (S14 for C_θ = tI + Σ_l Z_l(I⊗Γ_l)Z_lᵀ with interior
truth and (CE), by reduction to S15), `covariance_rate_calibration_commute`.
Observable kernel: `relative_boundary_observable_close`, `gridNondegenerate_iff`,
`*_observable`. Indicator nondegeneracy from (SB): `indicator_column_nondegenerate`,
`*_sb`. `cor:continuous-prediction-F`: `continuous_prediction_conditions` derives the
range, (SB) and grid conditions from bounded coefficients, diverging information,
pointwise empirical-cdf convergence of x_iᵀβ to a continuous F with slope ≥ c_F on an
interval; `continuous_prediction_calibration` (`_commute`) and
`continuous_prediction_covariance_rate`. Algebra: `piZero_eq_residual`,
`primaryMark_eq` (Ĉ^{-1/2}(y − Xβ̂) = Π_Ĉ Ĉ^{-1/2}C₀^{1/2}ξ), `secondaryMark_eq`
(refitted pseudo-outcome marks = Π_Ĉ z), `oracle_joint_law` (β̃ independent of Π₀ξ).


### WeakRank* and ScaleConvolution* (eleven modules)

`cor:data-driven-minp` (= main `cor:scale-main`), parts (b) and (c), from the
corollary's joint statistic-level consequences: vector convergence in law of the
primary statistics and conditional bounded-Lipschitz convergence of the secondary
vector law (the form of `PValues.ks_conditional`), with continuous marginal cdfs.
`WeakRankCalibration.minp_fixed`: for fixed B the rejection probability of the
symmetric minimum-p rule (eq:minp-symmetric, `ScaleRankLaw.pvalue`) converges, and
its limit lies between max{0,k+1−m}/N and k/N; `minp_fixed_limsup_liminf` is the
paper's limsup/liminf form; `minp_exchangeable` is the finite-sample exchangeable
bound; `minp_atomless`, `minp_uniform` give the atomless law of M and uniformity
of H(M) under any cross-scale dependence; `minp_growing` gives P(p̂ ≤ α) → α for
every B_n → ∞; `minp_rankValid` restates the result as
`ScaleUnconditionalCalibration.RankValid`. Part (a) (joint process convergence)
is mapped separately below. `prop:finite-grid-extension`:
`WeakRankFiniteGrid.finite_grid_ks` / `finite_grid_cvm` (multi-scale, Gaussian
limit Aξ, masses converging in probability; atomless limiting statistics; fixed-B
bounds and growing-B uniformity), single-scale exact limits `*_single`, covariance
forms `*_centered` (`centeredLaw_eq_factorLaw`, `factor_block_null_iff`: the
nondegeneracy hypothesis is exactly "not almost surely zero").
`eq:scale-convolution`: `ScaleConvolution.convolution` (W_λ(t) = ∫ k_λ(v)W_∞(t+v)dv,
k_λ(v) = λq(λv), q(z) = 30z²(1−z)² on [0,1]) and `scale_lipschitz`
(|W_λ − W_μ| ≤ C|log(λ/μ)| sup|W_∞|, C = (6/5)⁴ by `C_eq`).
`lem:relative-scale`: `ScaleConvolutionLemma.relative_scale_small` (I_n →_p I and
c/I_n →_p c/I from uniform empirical-cdf convergence and identified quantiles, for
any empirical quantile convention); primary replacement
`ScaleConvolutionModel.fitted_relative_scale_OS` / `fitted_relative_scale_F`
under the hypotheses of `thm:ordering-smooth` and `thm:covariance-replacement`;
cdf replacement `ScaleConvolutionRelative.cdf_replacement`; bundled
`relative_scale_lemma_OS` / `_F`; secondary replacement
`ScaleConvolutionModel.secondary_relative_scale` and the concrete O_S instance
`ScaleConvolutionSecondary.secondary_relative_scale_OS`. The proof differs from
the written one: it writes Ŵ_{λ_n} − Ŵ_{λ_0} as a scale integral and needs only
O_p(1) bounds because |log(λ_n/λ_0)| → 0.

- `ResidualProcesses.WeakRankContinuity.scaledThick_apply`
- `ResidualProcesses.WeakRankContinuity.scaledThick_nonneg`
- `ResidualProcesses.WeakRankContinuity.scaledThick_le`
- `ResidualProcesses.WeakRankContinuity.scaledThick_lipschitz`
- `ResidualProcesses.WeakRankContinuity.scaledThick_abs_le`
- `ResidualProcesses.WeakRankContinuity.indicator_le_scaledThick`
- `ResidualProcesses.WeakRankContinuity.closed_upper`
- `ResidualProcesses.WeakRankContinuity.bl_continuity_set`
- `ResidualProcesses.WeakRankContinuity.conditional_of_bl`
- `ResidualProcesses.WeakRankContinuity.limitProb_toMeasure`
- `ResidualProcesses.WeakRankContinuity.lawProb_tendsto`
- `ResidualProcesses.WeakRankContinuity.primary_of_law`
- `ResidualProcesses.WeakRankContinuity.law_of_primary`
- `ResidualProcesses.WeakRankJoint.pair_measurable`
- `ResidualProcesses.WeakRankJoint.jointLaw_real`
- `ResidualProcesses.WeakRankJoint.jointLaw_rect`
- `ResidualProcesses.WeakRankJoint.kernel_real_measurable`
- `ResidualProcesses.WeakRankJoint.jointLaw_rect_real`
- `ResidualProcesses.WeakRankJoint.abs_prod_sub_prod_le`
- `ResidualProcesses.WeakRankJoint.integral_tendsto_zero`
- `ResidualProcesses.WeakRankJoint.rect_tendsto`
- `ResidualProcesses.WeakRankJoint.productLaw_rect`
- `ResidualProcesses.WeakRankJoint.rectangles_isPiSystem`
- `ResidualProcesses.WeakRankJoint.rectangles_measurable`
- `ResidualProcesses.WeakRankJoint.rectangles_nhds`
- `ResidualProcesses.WeakRankJoint.joint_tendsto`
- `ResidualProcesses.WeakRankJoint.array_continuous`
- `ResidualProcesses.WeakRankJoint.array_entry_continuous`
- `ResidualProcesses.WeakRankJoint.comparisons_eventually`
- `ResidualProcesses.WeakRankJoint.frontier_rejection_subset`
- `ResidualProcesses.WeakRankJoint.tieSet_measurable`
- `ResidualProcesses.WeakRankJoint.nullSingleton_of_cdf_continuous`
- `ResidualProcesses.WeakRankJoint.tieSet_null`
- `ResidualProcesses.WeakRankJoint.fixed_rejection_tendsto`
- `ResidualProcesses.WeakRankJoint.product_bounds`
- `ResidualProcesses.WeakRankGrowing.level_null`
- `ResidualProcesses.WeakRankGrowing.minTail_continuous`
- `ResidualProcesses.WeakRankGrowing.tail_level_null`
- `ResidualProcesses.WeakRankGrowing.minTail_atomless`
- `ResidualProcesses.WeakRankGrowing.minCdf_continuous`
- `ResidualProcesses.WeakRankGrowing.minCdf_uniform`
- `ResidualProcesses.WeakRankGrowing.minCdf_level_null`
- `ResidualProcesses.WeakRankGrowing.indicator_one_nonneg'`
- `ResidualProcesses.WeakRankGrowing.indicator_one_le_one'`
- `ResidualProcesses.WeakRankGrowing.freq_nonneg`
- `ResidualProcesses.WeakRankGrowing.freq_le_one`
- `ResidualProcesses.WeakRankGrowing.freq_mono`
- `ResidualProcesses.WeakRankGrowing.rank_eq_sum`
- `ResidualProcesses.WeakRankGrowing.rank_col`
- `ResidualProcesses.WeakRankGrowing.inf'_close`
- `ResidualProcesses.WeakRankGrowing.score_close`
- `ResidualProcesses.WeakRankGrowing.pvalue_close`
- `ResidualProcesses.WeakRankGrowing.grid_bound`
- `ResidualProcesses.WeakRankGrowing.freq_array`
- `ResidualProcesses.WeakRankGrowing.freq_array_measurable`
- `ResidualProcesses.WeakRankGrowing.count_chebyshev`
- `ResidualProcesses.WeakRankGrowing.freq_deviation`
- `ResidualProcesses.WeakRankGrowing.experiment_fst`
- `ResidualProcesses.WeakRankGrowing.freq_tendsto`
- `ResidualProcesses.WeakRankGrowing.col_set_measurable`
- `ResidualProcesses.WeakRankGrowing.col_set_frontier`
- `ResidualProcesses.WeakRankGrowing.col_set_prob`
- `ResidualProcesses.WeakRankGrowing.min_set_measurable`
- `ResidualProcesses.WeakRankGrowing.min_set_frontier`
- `ResidualProcesses.WeakRankGrowing.min_set_prob`
- `ResidualProcesses.WeakRankGrowing.finite_union_tendsto`
- `ResidualProcesses.WeakRankGrowing.growing_pvalue_tendsto`
- `ResidualProcesses.WeakRankCalibration.pvalue_le_iff`
- `ResidualProcesses.WeakRankCalibration.pvalue_set_eq`
- `ResidualProcesses.WeakRankCalibration.floor_le_card`
- `ResidualProcesses.WeakRankCalibration.hypotheses_continuity`
- `ResidualProcesses.WeakRankCalibration.minp_fixed`
- `ResidualProcesses.WeakRankCalibration.minp_fixed_limsup_liminf`
- `ResidualProcesses.WeakRankCalibration.minp_exchangeable`
- `ResidualProcesses.WeakRankCalibration.minp_atomless`
- `ResidualProcesses.WeakRankCalibration.minp_uniform`
- `ResidualProcesses.WeakRankCalibration.minp_growing`
- `ResidualProcesses.WeakRankCalibration.experiment_eq_reference`
- `ResidualProcesses.WeakRankCalibration.minp_rankValid`
- WeakRankTransfer.bcf_integrable_comp (companion paper)
- WeakRankTransfer.continuitySet_map (companion paper)
- WeakRankTransfer.conditional_map (companion paper)
- WeakRankTransfer.integral_tendsto_zero_bound (companion paper)
- WeakRankTransfer.integral_dirac_prod (companion paper)
- WeakRankTransfer.slutsky_law (companion paper)
- WeakRankTransfer.slutsky_conditional (companion paper)
- WeakRankFiniteGrid.compProd_real (companion paper)
- WeakRankFiniteGrid.statKernel_markov (companion paper)
- WeakRankFiniteGrid.statKernel_apply (companion paper)
- WeakRankFiniteGrid.statKernel_apply' (companion paper)
- WeakRankFiniteGrid.experiment_stat_eq (companion paper)
- WeakRankFiniteGrid.factor_measurable (companion paper)
- WeakRankFiniteGrid.centeredLaw_eq_factorLaw (companion paper)
- WeakRankFiniteGrid.sqrt_row_ne_zero (companion paper)
- WeakRankFiniteGrid.factor_block_null_iff (companion paper)
- WeakRankFiniteGrid.ksStat_eq (companion paper)
- WeakRankFiniteGrid.ksMap_continuous (companion paper)
- WeakRankFiniteGrid.cvmMap_continuous (companion paper)
- WeakRankFiniteGrid.mulVec_block (companion paper)
- WeakRankFiniteGrid.ks_limit_atomless (companion paper)
- WeakRankFiniteGrid.cvm_limit_atomless (companion paper)
- WeakRankFiniteGrid.stat_calibration (companion paper)
- WeakRankFiniteGrid.finite_grid_ks (companion paper)
- WeakRankFiniteGrid.finite_grid_cvm (companion paper)
- WeakRankFiniteGrid.single_scale_exact (companion paper)
- WeakRankFiniteGrid.finite_grid_ks_single (companion paper)
- WeakRankFiniteGrid.finite_grid_cvm_single (companion paper)
- WeakRankFiniteGrid.finite_grid_ks_centered (companion paper)
- WeakRankFiniteGrid.finite_grid_cvm_centered (companion paper)
- WeakRankFiniteGrid.grid_max_lipschitz (companion paper)
- WeakRankFiniteGrid.grid_rms_lipschitz (companion paper)
- `ResidualProcesses.ScaleConvolution.q_eq`
- `ResidualProcesses.ScaleConvolution.baseSecond_of_nonpos`
- `ResidualProcesses.ScaleConvolution.baseSecond_of_one_le`
- `ResidualProcesses.ScaleConvolution.q'_eq`
- `ResidualProcesses.ScaleConvolution.q_hasDerivAt`
- `ResidualProcesses.ScaleConvolution.kernel_eq`
- `ResidualProcesses.ScaleConvolution.baseFirst_continuous`
- `ResidualProcesses.ScaleConvolution.g_hasDerivAt`
- `ResidualProcesses.ScaleConvolution.gDeriv_continuous`
- `ResidualProcesses.ScaleConvolution.q_add_eq`
- `ResidualProcesses.ScaleConvolution.step_representation`
- `ResidualProcesses.ScaleConvolution.sum_representation`
- `ResidualProcesses.ScaleConvolution.baseFirst_support`
- `ResidualProcesses.ScaleConvolution.convolution`
- `ResidualProcesses.ScaleConvolution.gDeriv_support`
- `ResidualProcesses.ScaleConvolution.C_eq_Ioi`
- `ResidualProcesses.ScaleConvolution.bump_bound`
- `ResidualProcesses.ScaleConvolution.increment_eq`
- `ResidualProcesses.ScaleConvolution.scale_lipschitz`
- `ResidualProcesses.ScaleConvolution.gDeriv_eq_poly`
- `ResidualProcesses.ScaleConvolution.gDeriv_continuousOn_abs`
- `ResidualProcesses.ScaleConvolution.C_eq`
- ScaleConvolutionRelative.quantile_close (companion paper)
- ScaleConvolutionRelative.quantile_small (companion paper)
- ScaleConvolutionRelative.range_small (companion paper)
- ScaleConvolutionRelative.scale_small (companion paper)
- ScaleConvolutionRelative.abs_log_sub_le (companion paper)
- ScaleConvolutionRelative.log_ratio_small (companion paper)
- ScaleConvolutionRelative.unifSmall_of_sup_le (companion paper)
- ScaleConvolutionRelative.unifBounded_of_le (companion paper)
- ScaleConvolutionRelative.path_replacement (companion paper)
- ScaleConvolutionRelative.cdf_replacement (companion paper)
- ScaleConvolutionRelative.bump_perturbation (companion paper)
- ScaleConvolutionRelative.log_integral_bound (companion paper)
- ScaleConvolutionRelative.fitted_increment_bound (companion paper)
- ScaleConvolutionModel.indicatorProcess_eq_of_vector (companion paper)
- ScaleConvolutionModel.indicator_sup_reduction (companion paper)
- ScaleConvolutionModel.patternRepresentative_measurable (companion paper)
- ScaleConvolutionModel.indicatorProcess_pattern_measurable (companion paper)
- ScaleConvolutionModel.oracle_indicator_bounded (companion paper)
- ScaleConvolutionModel.process_eq_smoothPath (companion paper)
- ScaleConvolutionModel.indicatorPath_eq (companion paper)
- ScaleConvolutionModel.inv_sqrt_mul_sum_abs_le (companion paper)
- ScaleConvolutionModel.abs_indicatorProcess_le_l2 (companion paper)
- ScaleConvolutionModel.unifSmall_of_sup_add (companion paper)
- ScaleConvolutionModel.indicatorProcess_smul_sub (companion paper)
- ScaleConvolutionModel.inv_sqrt_le_one (companion paper)
- ScaleConvolutionModel.fitted_relative_scale_general (companion paper)
- ScaleConvolutionModel.fitted_relative_scale_OS (companion paper)
- ScaleConvolutionModel.l2_mulVec_le_const (companion paper)
- ScaleConvolutionModel.fitted_relative_scale_F (companion paper)
- ScaleConvolutionModel.indicatorProcess_sub' (companion paper)
- ScaleConvolutionModel.secondary_relative_scale (companion paper)
- ScaleConvolutionLemma.relScale_pos (companion paper)
- ScaleConvolutionLemma.relative_scale_small (companion paper)
- ScaleConvolutionLemma.scale_ratio_bounded (companion paper)
- ScaleConvolutionLemma.unifSmall_finite (companion paper)
- ScaleConvolutionLemma.relative_scale_lemma_OS (companion paper)
- ScaleConvolutionLemma.relative_scale_lemma_F (companion paper)
- ScaleConvolutionSecondary.projection_quadratic_le (companion paper)
- ScaleConvolutionSecondary.leading_contraction (companion paper)
- ScaleConvolutionSecondary.secondary_marks_split (companion paper)
- ScaleConvolutionSecondary.root_score_tight (companion paper)
- ScaleConvolutionSecondary.secondary_relative_scale_OS (companion paper)

### JointScale* and ScaleConvolutionSecondaryF (nine modules)

`cor:data-driven-minp`, part (a), and the F secondary assertion of
`lem:relative-scale`. The vector of per-scale processes is one path on
`JointScaleIndex.JointIndex J I` (isometric to `J → ℓ∞(I)`, `norm_join`,
`vector_of_joint`). "Component tightness implies tightness of a finite product":
`finiteApproximation_of_slices`, `tight_of_slices`, `tight_vec_of_slices`,
`small_of_slices`. Primary: `JointScalePrimary.primary_joint` (per-scale outer weak
limits with tight limits plus joint finite-dimensional convergence to a stipulated
joint candidate with tight scale components give joint outer convergence and
identify the components) and `estimated_joint_of_oracle_limits` (joint (E2) form,
through `EstimatedProcesses.estimated_of_oracle_limit` on the joint index).
Secondary: `JointScaleSecondary.secondary_joint` (per-scale ingredients of
`thm:secondary` plus joint (S3); joint (S4) derived). Concrete smooth instances:
`JointScaleSmooth.estimated_projected_smooth_joint`, `estimated_whitened_smooth_joint`,
`secondary_projected_smooth_joint`, `secondary_whitened_smooth_joint` (one smooth
weight per scale; per-scale moduli and joint leading-path measurability derived).
Statistic level: `JointScaleStatistics.stat_primary`, `stat_conditional`,
`minp_fixed_of_processes`, `minp_growing_of_processes`, KS instances
`ks_minp_fixed`, `ks_minp_growing`; root CvM with fixed measures
(`JointScaleRootCvm.rootCvm_lipschitz`, `rootCvm_minp_fixed`, `rootCvm_minp_growing`);
implemented statistics under explicit per-scale replacement
(`law_replacement`, `conditional_replacement`, `minp_fixed_implemented`,
`minp_growing_implemented`); assembly `JointScaleCorollary.minp_fixed_of_joint_limits`,
`minp_growing_of_joint_limits`; relative scales `JointScaleRelative.primary_replacement`,
`secondary_replacement`. F secondary relative-scale replacement:
`ScaleConvolutionSecondaryF.secondary_relative_scale_F`, `secondary_relative_scale_F_path`.

- ScaleConvolutionSecondaryF.leading_identity_F (companion paper)
- ScaleConvolutionSecondaryF.leading_marks_F (companion paper)
- ScaleConvolutionSecondaryF.leading_contraction_F (companion paper)
- ScaleConvolutionSecondaryF.secondary_relative_scale_F (companion paper)
- ScaleConvolutionSecondaryF.secondary_relative_scale_F_path (companion paper)
- `ResidualProcesses.JointScaleIndex.JointIndex.scale_mk`
- `ResidualProcesses.JointScaleIndex.JointIndex.point_mk`
- `ResidualProcesses.JointScaleIndex.JointIndex.mk_scale_point`
- `ResidualProcesses.JointScaleIndex.JointIndex.ext`
- `ResidualProcesses.JointScaleIndex.slice_apply`
- `ResidualProcesses.JointScaleIndex.sliceCLM_apply`
- `ResidualProcesses.JointScaleIndex.slice_continuous`
- `ResidualProcesses.JointScaleIndex.slice_sub`
- `ResidualProcesses.JointScaleIndex.slice_add`
- `ResidualProcesses.JointScaleIndex.norm_slice_le`
- `ResidualProcesses.JointScaleIndex.slice_correction`
- `ResidualProcesses.JointScaleIndex.join_apply`
- `ResidualProcesses.JointScaleIndex.slice_join`
- `ResidualProcesses.JointScaleIndex.join_slice`
- `ResidualProcesses.JointScaleIndex.norm_join_le`
- `ResidualProcesses.JointScaleIndex.joinCLM_apply`
- `ResidualProcesses.JointScaleIndex.join_continuous`
- `ResidualProcesses.JointScaleIndex.join_sub`
- `ResidualProcesses.JointScaleIndex.join_sub'`
- `ResidualProcesses.JointScaleIndex.join_add'`
- `ResidualProcesses.JointScaleIndex.join_correction`
- `ResidualProcesses.JointScaleIndex.norm_le_iff`
- `ResidualProcesses.JointScaleIndex.lt_norm_iff`
- `ResidualProcesses.JointScaleIndex.norm_join`
- `ResidualProcesses.JointScaleIndex.lt_dist_iff`
- `ResidualProcesses.JointScaleIndex.dist_slice_le`
- `ResidualProcesses.JointScaleIndex.join_coord_measurable`
- `ResidualProcesses.JointScaleIndex.slice_precompose_jointNet`
- `ResidualProcesses.JointScaleIndex.finiteApproximation_of_slices`
- `ResidualProcesses.JointScaleIndex.tight_of_coordinates`
- `ResidualProcesses.JointScaleIndex.tight_of_slices`
- `ResidualProcesses.JointScaleIndex.tight_vec_of_slices`
- `ResidualProcesses.JointScaleIndex.small_of_slices`
- `ResidualProcesses.JointScaleIndex.small_vec_of_slices`
- `ResidualProcesses.JointScaleIndex.crossTerm_of_eq`
- `ResidualProcesses.JointScaleIndex.crossTerm_of_ne`
- `ResidualProcesses.JointScaleIndex.crossTerm_nonneg`
- `ResidualProcesses.JointScaleIndex.crossTerm_comm`
- `ResidualProcesses.JointScaleIndex.crossTerm_triangle`
- `ResidualProcesses.JointScaleIndex.dist_eq`
- `ResidualProcesses.JointScaleIndex.dist_mk_same`
- `ResidualProcesses.JointScaleIndex.scale_eq_of_dist_lt`
- `ResidualProcesses.JointScaleIndex.dist_point_le`
- `ResidualProcesses.JointScaleIndex.totallyBounded_univ`
- `ResidualProcesses.JointScaleIndex.exists_pos_le_finite`
- `ResidualProcesses.JointScaleIndex.uniformContinuous_of_slices`
- `ResidualProcesses.JointScalePrimary.boundedUpperMean_comp`
- `ResidualProcesses.JointScalePrimary.primary_joint_of_approximation`
- `ResidualProcesses.JointScalePrimary.primary_joint`
- `ResidualProcesses.JointScalePrimary.split_continuous`
- `ResidualProcesses.JointScalePrimary.split_join`
- `ResidualProcesses.JointScalePrimary.vector_of_joint`
- `ResidualProcesses.JointScalePrimary.estimated_joint_of_oracle_limits`
- `ResidualProcesses.JointScaleSecondary.jointRho_same`
- `ResidualProcesses.JointScaleSecondary.jointRho_cross`
- `ResidualProcesses.JointScaleSecondary.jointZeta_nonneg`
- `ResidualProcesses.JointScaleSecondary.le_jointZeta`
- `ResidualProcesses.JointScaleSecondary.budget_shift`
- `ResidualProcesses.JointScaleSecondary.tail_shift`
- `ResidualProcesses.JointScaleSecondary.joint_modulus`
- `ResidualProcesses.JointScaleSecondary.joint_domination`
- `ResidualProcesses.JointScaleSecondary.jointZeta_tendsto`
- `ResidualProcesses.JointScaleSecondary.secondary_joint`
- `ResidualProcesses.JointScaleStatistics.statVec_apply`
- `ResidualProcesses.JointScaleStatistics.statVec_continuous`
- `ResidualProcesses.JointScaleStatistics.statVec_lipschitz`
- `ResidualProcesses.JointScaleStatistics.ksVec_apply`
- `ResidualProcesses.JointScaleStatistics.ks_lipschitz`
- `ResidualProcesses.JointScaleStatistics.stat_primary`
- `ResidualProcesses.JointScaleStatistics.stat_conditional`
- `ResidualProcesses.JointScaleStatistics.minp_fixed_of_processes`
- `ResidualProcesses.JointScaleStatistics.minp_growing_of_processes`
- `ResidualProcesses.JointScaleStatistics.ks_minp_fixed`
- `ResidualProcesses.JointScaleStatistics.ks_minp_growing`
- `ResidualProcesses.JointScaleStatistics.vector_small`
- `ResidualProcesses.JointScaleStatistics.law_replacement`
- `ResidualProcesses.JointScaleStatistics.conditional_replacement`
- `ResidualProcesses.JointScaleStatistics.minp_fixed_implemented`
- `ResidualProcesses.JointScaleStatistics.minp_growing_implemented`
- JointScaleRootCvm.upper_integral_add_le (companion paper)
- JointScaleRootCvm.upper_integral_ofReal_le (companion paper)
- JointScaleRootCvm.upper_mean_add_le (companion paper)
- JointScaleRootCvm.sq_le_norm_sq (companion paper)
- JointScaleRootCvm.measureCvm_nonneg (companion paper)
- JointScaleRootCvm.measureCvm_le_norm_sq (companion paper)
- JointScaleRootCvm.sq_add_le_weighted (companion paper)
- JointScaleRootCvm.measureCvm_add_le (companion paper)
- JointScaleRootCvm.sqrt_le_of_weighted (companion paper)
- JointScaleRootCvm.rootCvm_add_le (companion paper)
- JointScaleRootCvm.rootCvm_le_norm (companion paper)
- JointScaleRootCvm.rootCvm_lipschitz (companion paper)
- JointScaleRootCvm.rootCvm_minp_fixed (companion paper)
- JointScaleRootCvm.rootCvm_minp_growing (companion paper)
- `ResidualProcesses.JointScaleCorollary.secondary_joint_deterministic`
- `ResidualProcesses.JointScaleCorollary.limit_measurable`
- `ResidualProcesses.JointScaleCorollary.minp_fixed_of_joint_limits`
- `ResidualProcesses.JointScaleCorollary.minp_growing_of_joint_limits`
- JointScaleRelative.lt_dist_path_iff (companion paper)
- JointScaleRelative.dist_path_le_event (companion paper)
- JointScaleRelative.joint_dist_small (companion paper)
- JointScaleRelative.primary_replacement (companion paper)
- JointScaleRelative.secondary_replacement (companion paper)
- JointScaleSmooth.estimated_projected_smooth_joint (companion paper)
- JointScaleSmooth.estimated_whitened_smooth_joint (companion paper)
- JointScaleSmooth.secondary_projected_smooth_joint (companion paper)
- JointScaleSmooth.secondary_whitened_smooth_joint (companion paper)

### JointScale implemented statistics (five modules)

`cor:data-driven-minp` for the implemented statistics. The per-scale results of
`prop:implemented-pvalues` give convergence in law of each statistic; the joint
law across scales is obtained by showing that each implemented statistic is within
`o_p(1)` of a fixed 1-Lipschitz functional of the process
(`JointScaleImplementedCore.rootCvm_primary_approx`, `rootCvm_conditional_approx`,
`modulus_of_outer_limit`, `conditional_modulus_of_limit`, `minp_fixed_impl`,
`minp_growing_impl`). Grid KS (supremum over the specified support, with the
coverage and moduli of `lem:sampled-ks`): `JointScaleImplementedKS.gridKS_minp_fixed`,
`gridKS_minp_growing`, `gridKS_minp_fixed_of_limits`, `gridKS_minp_growing_of_limits`.
Empirical root CvM, raw-cdf route: `JointScaleImplementedCvM.empiricalCvm_minp_fixed`,
`empiricalCvm_minp_growing`; Euclidean route: `euclideanCvm_minp_fixed`,
`euclideanCvm_minp_growing`; ideal smoothed-measure root CvM with the data-dependent
measure: `smoothedCvm_minp_fixed`, `smoothedCvm_minp_growing`. Stored RSS gives the
same p-value (`JointScaleRankInvariance.pvalue_gridRSS_eq`,
`pvalue_strictMono_invariant`). Localized (O3-L) joint instances:
`JointScaleLocalized.estimated_projected_smooth_localized_joint`,
`estimated_whitened_smooth_localized_joint`.

- JointScaleRankInvariance.rank_neg_strictMono (companion paper)
- JointScaleRankInvariance.scaleScore_strictMono (companion paper)
- JointScaleRankInvariance.pvalue_strictMono_invariant (companion paper)
- JointScaleRankInvariance.pvalue_gridRSS_eq (companion paper)
- JointScaleImplementedCore.nearTest_nonneg (companion paper)
- JointScaleImplementedCore.nearTest_le (companion paper)
- JointScaleImplementedCore.nearTest_of_mem (companion paper)
- JointScaleImplementedCore.nearTest_of_far (companion paper)
- JointScaleImplementedCore.nearTest_lipschitz (companion paper)
- JointScaleImplementedCore.nearBCF_apply (companion paper)
- JointScaleImplementedCore.integral_nearTest_le (companion paper)
- JointScaleImplementedCore.far_eventually_le (companion paper)
- JointScaleImplementedCore.far_le_of_bl (companion paper)
- JointScaleImplementedCore.abs_sqrt_sub_sqrt_le (companion paper)
- JointScaleImplementedCore.rootCvm_close_near_compact (companion paper)
- JointScaleImplementedCore.modulus_near_compact (companion paper)
- JointScaleImplementedCore.rootCvm_primary_approx (companion paper)
- JointScaleImplementedCore.rootCvm_conditional_approx (companion paper)
- JointScaleImplementedCore.modulus_of_outer_limit (companion paper)
- JointScaleImplementedCore.conditional_modulus_of_limit (companion paper)
- JointScaleImplementedCore.primary_comp (companion paper)
- JointScaleImplementedCore.conditional_comp (companion paper)
- JointScaleImplementedCore.tight_comp (companion paper)
- JointScaleImplementedCore.impl_primary (companion paper)
- JointScaleImplementedCore.impl_conditional (companion paper)
- JointScaleImplementedCore.minp_fixed_impl (companion paper)
- JointScaleImplementedCore.minp_growing_impl (companion paper)
- JointScaleImplementedKS.gridStatistic_lipschitz (companion paper)
- JointScaleImplementedKS.supportKS_lipschitz (companion paper)
- JointScaleImplementedKS.gridStatistic_continuous (companion paper)
- JointScaleImplementedKS.gridKS_herrp (companion paper)
- JointScaleImplementedKS.gridKS_herrs (companion paper)
- JointScaleImplementedKS.gridKS_vec_measurable (companion paper)
- JointScaleImplementedKS.gridKS_minp_fixed (companion paper)
- JointScaleImplementedKS.gridKS_minp_growing (companion paper)
- JointScaleImplementedKS.gridKS_moduli_of_limits (companion paper)
- JointScaleImplementedKS.gridKS_minp_fixed_of_limits (companion paper)
- JointScaleImplementedKS.gridKS_minp_growing_of_limits (companion paper)
- JointScaleImplementedCvM.precompose_lipschitz (companion paper)
- JointScaleImplementedCvM.cvmPath_lipschitz (companion paper)
- JointScaleImplementedCvM.cvmPath_continuous (companion paper)
- JointScaleImplementedCvM.idealCvm_lipschitz (companion paper)
- JointScaleImplementedCvM.statVec_idealCvm (companion paper)
- JointScaleImplementedCvM.cvm_herrp (companion paper)
- JointScaleImplementedCvM.cvm_herrs (companion paper)
- JointScaleImplementedCvM.fittedCvm_minp_fixed (companion paper)
- JointScaleImplementedCvM.fittedCvm_minp_growing (companion paper)
- JointScaleImplementedCvM.rootCvm_empirical_eq_gridRoot (companion paper)
- JointScaleImplementedCvM.rootCvm_empirical_eq_gridRoot_real (companion paper)
- JointScaleImplementedCvM.empirical_gridRoot_eq (companion paper)
- JointScaleImplementedCvM.empirical_gridRoot_eq_real (companion paper)
- JointScaleImplementedCvM.goodEvents_of_euclidean (companion paper)
- JointScaleImplementedCvM.empiricalCvm_minp_fixed (companion paper)
- JointScaleImplementedCvM.empiricalCvm_minp_growing (companion paper)
- JointScaleImplementedCvM.euclideanCvm_minp_fixed (companion paper)
- JointScaleImplementedCvM.euclideanCvm_minp_growing (companion paper)
- JointScaleImplementedCvM.smoothedCvm_minp_fixed (companion paper)
- JointScaleImplementedCvM.smoothedCvm_minp_growing (companion paper)
- JointScaleLocalized.estimated_projected_smooth_localized_joint (companion paper)
- JointScaleLocalized.estimated_whitened_smooth_localized_joint (companion paper)

### ScalarF* (thirteen modules)

Scalar-rank F results. `cor:crossed-F` (complete `L`-way crossing, `L ≥ 2`, any
replication, zero variances allowed, actual global ML/REML):
`ScalarFCrossedCalibration.fixed_level` / `columns_fixed_level` (fixed B: limit
⌊α(B+1)⌋/(B+1)), `growing_level` / `columns_growing_level` (any B_n → ∞: limit α),
`rejection_approx` (arbitrary B_n, k_n); the implemented relative range of the
fitted F ordering is exactly 2|β̂| (`ScalarFColumns.interval_eq`,
`relative_weight`); exact process identities W(q) = Δ(q)Z_n/√18 and
W_b(q) = Δ(q)Z_b/√18 (`ScalarFProcess.primary_representation`,
`secondary_representation`); process limits in `BoundedPath ℝ`
(`ScalarFCrossedProcess.fixed_scale_limit`, `relative_scale_limit`,
`secondary_bl`). `thm:omitted-crossed-power` (row intercepts fitted, omitted
column intercepts): `ScalarFOCFit.gls_ols` (α̂ = Ȳ, β̂ = xᵀy/‖x‖² at every feasible
fit), `estimator_limits` (σ̂² − (σ² + τ_n²) → 0, û → u), `ScalarFOCSampling.numerator_law`
(VN), `slope_nonzero`, `ScalarFOCPower.rank_identity` (exact ranks of |Z_n| among
absolute standard-normal references, every positive scale, indicators, relative
scales, β = 0), `actual_scalar`, `consistency_fixed`, `consistency_growing`,
`local_limit` (Z_n ⇝ N(0,1+c)), `local_power_growing` (LP), `local_power_fixed`,
`binomial_formula`. `cor:nested-blindness`, F part: `ScalarFNested.noise_consistency`,
`fixed_level`, `growing_level`, `columns_*` (any law of the subject effects; no
moment or independence assumption, by a direct likelihood squeeze `noise_bounds`).
`cor:crossed-quadratic-power`: `ScalarFQuadratic.estimator_limits`
(σ̂² → σ² + 2γ²/9, intercept variances recovered, α̂ − (α + 2γ/3) → 0, β̂ → β),
`consistency_fixed`, `consistency_growing` (γ ≠ 0). The Cholesky variant F_C is
mapped separately (`CholeskyWhitening`).

- `ResidualProcesses.ScalarFRankLaw.rank_identity`
- `ResidualProcesses.ScalarFRankLaw.rank_ae`
- `ResidualProcesses.ScalarFRankLaw.reference_law`
- `ResidualProcesses.ScalarFRankLaw.reference_measurable`
- `ResidualProcesses.ScalarFRankLaw.probability`
- `ResidualProcesses.ScalarFRankLaw.fittedRank_pos`
- `ResidualProcesses.ScalarFRankLaw.zero_cutoff`
- `ResidualProcesses.ScalarFLimits.calibration`
- `ResidualProcesses.ScalarFLimits.calibration_fixed`
- `ResidualProcesses.ScalarFLimits.calibration_growing`
- `ResidualProcesses.ScalarFLimits.ratio_fixed`
- `ResidualProcesses.ScalarFLimits.ratio_growing`
- `ResidualProcesses.ScalarFLimits.array_rank`
- `ResidualProcesses.ScalarFLimits.first_marginal`
- `ResidualProcesses.ScalarFLimits.reference_marginal`
- `ResidualProcesses.ScalarFLimits.reference_tight`
- `ResidualProcesses.ScalarFLimits.consistency_fixed`
- `ResidualProcesses.ScalarFLimits.consistency_growing`
- `ResidualProcesses.ScalarFLimits.varying_quotient_cdf`
- `ResidualProcesses.ScalarFColumns.Column`
- `ResidualProcesses.ScalarFColumns.relative_weight`
- `ResidualProcesses.ScalarFColumns.sorted_eq_min`
- `ResidualProcesses.ScalarFColumns.sorted_eq_max`
- `ResidualProcesses.ScalarFColumns.profile_sum`
- `ResidualProcesses.ScalarFColumns.grid_count`
- `ResidualProcesses.ScalarFColumns.obs_card`
- `ResidualProcesses.ScalarFColumns.interval_eq`
- `ResidualProcesses.ScalarFProcess.coefficient_delta`
- `ResidualProcesses.ScalarFProcess.sqrt_identity`
- `ResidualProcesses.ScalarFProcess.primary_representation`
- `ResidualProcesses.ScalarFProcess.secondary_representation`
- `ResidualProcesses.ScalarFProcess.grid_process`
- `ResidualProcesses.ScalarFProcess.sigma_bounds`
- `ResidualProcesses.ScalarFProcess.delta_bound`
- `ResidualProcesses.ScalarFProcess.deltaPath_apply`
- `ResidualProcesses.ScalarFProcess.path_apply`
- `ResidualProcesses.ScalarFProcess.sigma_param_bound`
- `ResidualProcesses.ScalarFProcess.deltaPath_dist`
- `ResidualProcesses.ScalarFProcess.deltaPath_continuousOn`
- `ResidualProcesses.ScalarFProcess.path_continuousOn`
- `ResidualProcesses.ScalarFProcess.pathMap_eq`
- `ResidualProcesses.ScalarFProcess.pathMap_measurable`
- `ResidualProcesses.ScalarFProcess.pathMap_continuousOn`
- `ResidualProcesses.ScalarFProcessLimit.tail_choice`
- `ResidualProcesses.ScalarFProcessLimit.small_difference`
- `ResidualProcesses.ScalarFProcessLimit.integral_tendsto_of_small`
- `ResidualProcesses.ScalarFProcessLimit.ball_subset`
- `ResidualProcesses.ScalarFProcessLimit.primary_limit`
- `ResidualProcesses.ScalarFProcessLimit.conditional_limit`
- `ResidualProcesses.ScalarFProcessLimit.small_dist_of_continuousAt`
- `ResidualProcesses.ScalarFCrossedCalibration.crossed_covariance`
- `ResidualProcesses.ScalarFCrossedCalibration.contrast_cdf`
- `ResidualProcesses.ScalarFCrossedCalibration.actual_scalar`
- `ResidualProcesses.ScalarFCrossedCalibration.rejection_approx`
- `ResidualProcesses.ScalarFCrossedCalibration.fixed_level`
- `ResidualProcesses.ScalarFCrossedCalibration.growing_level`
- `ResidualProcesses.ScalarFCrossedCalibration.columns_fixed_level`
- `ResidualProcesses.ScalarFCrossedCalibration.columns_growing_level`
- `ResidualProcesses.ScalarFOCGeometry.ocCovariance_eq`
- `ResidualProcesses.ScalarFOCGeometry.card_obs`
- `ResidualProcesses.ScalarFOCGeometry.row_fun_sum`
- `ResidualProcesses.ScalarFOCGeometry.colInc_gram`
- `ResidualProcesses.ScalarFOCGeometry.design_factor`
- `ResidualProcesses.ScalarFOCGeometry.Pcol_design`
- `ResidualProcesses.ScalarFOCGeometry.Pcol_symm`
- `ResidualProcesses.ScalarFOCGeometry.Pcol_idem`
- `ResidualProcesses.ScalarFOCGeometry.E_projector`
- `ResidualProcesses.ScalarFOCGeometry.profile_sum_zero`
- `ResidualProcesses.ScalarFOCGeometry.slope_orth`
- `ResidualProcesses.ScalarFOCGeometry.design_injective`
- `ResidualProcesses.ScalarFOCGeometry.Pcol_projection`
- `ResidualProcesses.ScalarFOCGeometry.colInc_cov`
- `ResidualProcesses.ScalarFOCGeometry.Pcol_rank`
- `ResidualProcesses.ScalarFOCGeometry.E_rank`
- `ResidualProcesses.ScalarFOCGeometry.colInc_rowBlock`
- `ResidualProcesses.ScalarFOCGeometry.Pcol_rowBlock`
- `ResidualProcesses.ScalarFOCGeometry.rowBlock_Pcol`
- `ResidualProcesses.ScalarFOCGeometry.Pcol_fixed`
- `ResidualProcesses.ScalarFOCGeometry.Pcol_errorBlock`
- `ResidualProcesses.ScalarFOCGeometry.errorBlock_props`
- `ResidualProcesses.ScalarFOCGeometry.E_errorBlock`
- `ResidualProcesses.ScalarFOCGeometry.H_projector`
- `ResidualProcesses.ScalarFOCGeometry.E_H`
- `ResidualProcesses.ScalarFOCGeometry.H_E`
- `ResidualProcesses.ScalarFOCGeometry.errorBlock_split`
- `ResidualProcesses.ScalarFOCGeometry.cov_rowBlock`
- `ResidualProcesses.ScalarFOCGeometry.cov_errorBlock`
- `ResidualProcesses.ScalarFOCGeometry.cov_E`
- `ResidualProcesses.ScalarFOCGeometry.cov_H`
- `ResidualProcesses.ScalarFOCGeometry.E_design`
- `ResidualProcesses.ScalarFOCGeometry.H_design`
- `ResidualProcesses.ScalarFOCGeometry.rowBlock_design`
- `ResidualProcesses.ScalarFOCGeometry.errorBlock_dimension`
- `ResidualProcesses.ScalarFOCGeometry.rowBlock_dimension`
- `ResidualProcesses.ScalarFOCGeometry.E_dimension`
- `ResidualProcesses.ScalarFOCGeometry.H_dimension`
- `ResidualProcesses.ScalarFOCSampling.block_law`
- `ResidualProcesses.ScalarFOCSampling.factor_energy`
- `ResidualProcesses.ScalarFOCSampling.error_energy`
- `ResidualProcesses.ScalarFOCSampling.groupSize_rows`
- `ResidualProcesses.ScalarFOCSampling.sampling`
- `ResidualProcesses.ScalarFOCSampling.cells_card`
- `ResidualProcesses.ScalarFOCSampling.colInc_within`
- `ResidualProcesses.ScalarFOCSampling.rowInc_within`
- `ResidualProcesses.ScalarFOCSampling.col_gram`
- `ResidualProcesses.ScalarFOCSampling.quad_expand`
- `ResidualProcesses.ScalarFOCSampling.quadratic_form`
- `ResidualProcesses.ScalarFOCSampling.numerator_law`
- `ResidualProcesses.ScalarFOCSampling.slope_quadratic`
- `ResidualProcesses.ScalarFOCSampling.slope_nonzero`
- `ResidualProcesses.ScalarFOCFit.estimate_bounds`
- `ResidualProcesses.ScalarFOCFit.gls_ols`
- `ResidualProcesses.ScalarFOCFit.dims`
- `ResidualProcesses.ScalarFOCFit.fit_identification`
- `ResidualProcesses.ScalarFOCFit.ratio_small`
- `ResidualProcesses.ScalarFOCFit.estimator_limits_tail`
- `ResidualProcesses.ScalarFOCFit.estimator_limits`
- `ResidualProcesses.ScalarFOCPower.scalar_limit`
- `ResidualProcesses.ScalarFOCPower.limit_law`
- `ResidualProcesses.ScalarFOCPower.contrast_eq`
- `ResidualProcesses.ScalarFOCPower.rank_identity`
- `ResidualProcesses.ScalarFOCPower.actual_scalar`
- `ResidualProcesses.ScalarFOCPower.contrast_measurable`
- `ResidualProcesses.ScalarFOCPower.law_cdf`
- `ResidualProcesses.ScalarFOCPower.local_cdf`
- `ResidualProcesses.ScalarFOCPower.tendstoInDistribution_of_map_eq`
- `ResidualProcesses.ScalarFOCPower.local_limit`
- `ResidualProcesses.ScalarFOCPower.divergence`
- `ResidualProcesses.ScalarFOCPower.consistency_fixed`
- `ResidualProcesses.ScalarFOCPower.consistency_growing`
- `ResidualProcesses.ScalarFOCPower.local_power_growing`
- `ResidualProcesses.ScalarFOCPower.binomial_formula`
- `ResidualProcesses.ScalarFOCPower.local_power_fixed`
- ScalarFNested.loss_add (companion paper)
- ScalarFNested.loss_strict_decrease (companion paper)
- ScalarFNested.noise_bounds (companion paper)
- ScalarFNested.errorBlock_rowInc (companion paper)
- ScalarFNested.quadratic_rowInc_vec (companion paper)
- ScalarFNested.slope_unchanged (companion paper)
- ScalarFNested.pure_error_covariance (companion paper)
- ScalarFNested.response_split (companion paper)
- ScalarFNested.contrast_response (companion paper)
- ScalarFNested.error_energy_response (companion paper)
- ScalarFNested.noise_consistency (companion paper)
- ScalarFNested.contrast_cdf (companion paper)
- ScalarFNested.actual_scalar (companion paper)
- ScalarFNested.fixed_level (companion paper)
- ScalarFNested.growing_level (companion paper)
- ScalarFNested.columns_fixed_level (companion paper)
- ScalarFNested.columns_growing_level (companion paper)

### CholeskyWhitening* (three modules)

The Cholesky variant `F_C` in `cor:nested-blindness` ("Here F_C = F") and
`thm:omitted-crossed-power` ("This also holds for F_C"). General algebra of the
implemented structured Cholesky construction (numerical/GOFLMM/src/sqrtfactor.jl):
`CholeskyWhitening.cholA_gram` (AᵀA = V for A = I + Zλ(I+R)⁻¹Zλᵀ, RᵀR = I + ZλᵀZλ),
`cholA_inv`, `cholB_whitens`, `cholA_transpose_inv`, uniqueness and existence of the
Cholesky factor (`cholesky_unique`, `exists_isCholeskyFactor_of_posDef`). Diagonal
case: `isDiag_of_upper_of_gram`, `cholA_eq_sqrt` (A is the principal root of V),
`cholB_eq_inv_sqrt`, `scalar_intercept_root_eq_sqrt` (any grouping, balanced or not,
any θ). For the fitted one-factor intercept models of both results,
`CholeskyWhiteningF.fittedRankC_eq` proves that the fitted F_C rank equals the fitted
F rank for every response, feasible fit, reference draw and column choice, and
`CholeskyWhiteningScalarF` restates the conclusions for F_C (`oc_rank_identity`,
`oc_consistency_fixed`, `oc_consistency_growing`, `oc_local_power_growing`,
`oc_local_power_fixed`, `nested_fixed_level`, `nested_growing_level`,
`nested_columns_fixed_level`, `nested_columns_growing_level`).

- CholeskyWhitening.one_add_transpose (companion paper)
- CholeskyWhitening.key_identity (companion paper)
- CholeskyWhitening.cholA_gram (companion paper)
- CholeskyWhitening.cholA_mul_cholB (companion paper)
- CholeskyWhitening.cholB_mul_cholA (companion paper)
- CholeskyWhitening.cholA_inv (companion paper)
- CholeskyWhitening.cholB_whitens (companion paper)
- CholeskyWhitening.cholA_transpose_inv (companion paper)
- CholeskyWhitening.upper_mul_diag (companion paper)
- CholeskyWhitening.isCholeskyFactor_det_pos (companion paper)
- CholeskyWhitening.isCholeskyFactor_one_add_det_pos (companion paper)
- CholeskyWhitening.isCholeskyFactor_isUnit_det (companion paper)
- CholeskyWhitening.isCholeskyFactor_isUnit_one_add_det (companion paper)
- CholeskyWhitening.isDiag_of_upper_of_gram (companion paper)
- CholeskyWhitening.isCholeskyFactor_isDiag (companion paper)
- CholeskyWhitening.upper_inv_diag (companion paper)
- CholeskyWhitening.cholesky_unique (companion paper)
- CholeskyWhitening.exists_isCholeskyFactor_of_posDef (companion paper)
- CholeskyWhitening.isCholeskyFactor_diagonal_sqrt (companion paper)
- CholeskyWhitening.gram_isDiag_of_disjoint (companion paper)
- CholeskyWhitening.incidence_disjoint (companion paper)
- CholeskyWhitening.disjoint_mul_diagonal (companion paper)
- CholeskyWhitening.disjoint_smul (companion paper)
- CholeskyWhitening.randomGram_isDiag (companion paper)
- CholeskyWhitening.randomGram_diag_pos (companion paper)
- CholeskyWhitening.relCov_posSemidef (companion paper)
- CholeskyWhitening.randomGram_posDef (companion paper)
- CholeskyWhitening.exists_cholesky_randomGram (companion paper)
- CholeskyWhitening.cholA_diagonal (companion paper)
- CholeskyWhitening.diagonal_conj_props (companion paper)
- CholeskyWhitening.cholA_eq_diagonal_form (companion paper)
- CholeskyWhitening.cholA_symm_psd (companion paper)
- CholeskyWhitening.one_le_cholA (companion paper)
- CholeskyWhitening.cholA_mul_self (companion paper)
- CholeskyWhitening.cholA_eq_sqrt (companion paper)
- CholeskyWhitening.cholB_eq_inv_sqrt (companion paper)
- CholeskyWhitening.cholesky_root_eq_sqrt (companion paper)
- CholeskyWhitening.cholesky_whitener_eq (companion paper)
- CholeskyWhitening.exists_isCholeskyFactor (companion paper)
- CholeskyWhitening.groupIncidence_gram_isDiag (companion paper)
- CholeskyWhitening.scalar_intercept_root_eq_sqrt (companion paper)
- CholeskyWhiteningF.gridProcess_eq_with (companion paper)
- CholeskyWhiteningF.fittedRank_eq_with (companion paper)
- CholeskyWhiteningF.variance_nonneg (companion paper)
- CholeskyWhiteningF.covariance_eq (companion paper)
- CholeskyWhiteningF.relDesign_gram_isDiag (companion paper)
- CholeskyWhiteningF.exists_cholesky (companion paper)
- CholeskyWhiteningF.cholFactor_spec (companion paper)
- CholeskyWhiteningF.eq_cholFactor (companion paper)
- CholeskyWhiteningF.cholRoot_eq_sqrt (companion paper)
- CholeskyWhiteningF.primaryC_eq (companion paper)
- CholeskyWhiteningF.fittedRankC_eq (companion paper)
- CholeskyWhiteningF.fittedRankC_cholFactor_eq (companion paper)
- CholeskyWhiteningScalarF.rank_identity (companion paper)
- CholeskyWhiteningScalarF.probability (companion paper)
- CholeskyWhiteningScalarF.oc_rank_identity (companion paper)
- CholeskyWhiteningScalarF.oc_actual_scalar (companion paper)
- CholeskyWhiteningScalarF.oc_consistency_fixed (companion paper)
- CholeskyWhiteningScalarF.oc_consistency_growing (companion paper)
- CholeskyWhiteningScalarF.oc_local_power_growing (companion paper)
- CholeskyWhiteningScalarF.oc_local_power_fixed (companion paper)
- CholeskyWhiteningScalarF.nested_actual_scalar (companion paper)
- CholeskyWhiteningScalarF.nested_fixed_level (companion paper)
- CholeskyWhiteningScalarF.nested_growing_level (companion paper)
- CholeskyWhiteningScalarF.nested_columns_fixed_level (companion paper)
- CholeskyWhiteningScalarF.nested_columns_growing_level (companion paper)

### RadialGeneral* and NestedSmooth* (nineteen modules)

`lem:radial-conditioning` (general rank and orderings), the general radial
calibration, and `thm:nested-smooth`. `RadialGeneral.radial_conditioning`: for a
symmetric idempotent `R_n` of rank → ∞ with `R y = σRε`, `Rε` independent of
`(I−R)y`, and measurable orderings, scales and σ̂ of the summary
`𝒜 = σ{(I−R)y, ‖Ry‖²}`, the exact conditional kernel of the process vector given
`𝒜` is the law of `(d_n√r_n/‖R_nξ‖)(G_nj)_j` with one ξ for all j, and the coupling
error tends to zero in conditional probability, in probability, in the supremum
norm over all j and t when `d_n →_p 1` (`marks_conditional_kernel`,
`radial_conditioning_bl`). `radial_scale_calibration` /
`radial_scale_calibration_of_ratio`: with (PN) and noise consistency, the
statistic-vector kernel identity and both RankValid conclusions. General limits
`gaussian_fdd_conditional`, `radial_fdd_conditional`, `radial_fdd_unconditional`,
`radial_functional_limit`, `radial_secondary_functional`. `thm:nested-smooth`:
`NestedSmooth.nested_smooth_calibration` (O, O_U, O_V; fixed or relative columns;
grid KS or CvM; approximate global ML/REML with measurable summary selection;
conditional kernel and both RankValid conclusions; σ̂² → σ²; (PN) derived,
`pn_in_probability`), explicit fits on events of probability → 1
(`explicitEvent_prob`, `exact_fit_summary`, `fit_consistency`), finite-dimensional
limits `nested_fdd_limit` (kernel `popKernel` = eq. nested-kernel, `gram_empKernel`,
`empKernel_converges`), functional limits `nested_functional_limit` (joint over
finitely many fixed scales, tight limit with uniformly continuous paths, primary
outer weak convergence and conditional secondary bounded-Lipschitz convergence in
outer probability; `fittedCdf_uniform`), and nondegeneracy
`nested_limit_nondegenerate` (positive variance at every scale and threshold).

- RadialGeneral.residual_eq (companion paper)
- RadialGeneral.basis_orthonormal (companion paper)
- RadialGeneral.basis_spans (companion paper)
- RadialGeneral.dim_eq_rank (companion paper)
- RadialGeneral.basis_transpose_proj (companion paper)
- RadialGeneral.sqNorm_basis (companion paper)
- RadialGeneral.sqNorm_proj (companion paper)
- RadialGeneral.proj_eq_zero_of_dim (companion paper)
- RadialGeneral.coords_measurable (companion paper)
- RadialGeneral.coords_law (companion paper)
- RadialGeneral.coords_norm_sq (companion paper)
- RadialGeneral.coords_reconstruction (companion paper)
- RadialGeneral.summary_measurable (companion paper)
- RadialGeneral.radialMark_measurable (companion paper)
- RadialGeneral.markKernel_apply (companion paper)
- RadialGeneral.sphereMark_measurable (companion paper)
- RadialGeneral.directionDraw_measurable (companion paper)
- RadialGeneral.directionDraw_law (companion paper)
- RadialGeneral.coords_nonzero_ae (companion paper)
- RadialGeneral.sphere_mark_identity (companion paper)
- RadialGeneral.sphere_kernel_eq (companion paper)
- RadialGeneral.marks_conditional_kernel (companion paper)
- RadialGeneral.processMap_measurable (companion paper)
- RadialGeneral.radialFactor_eq (companion paper)
- RadialGeneral.process_conditional_kernel (companion paper)
- RadialGeneral.process_kernel_apply (companion paper)
- RadialGeneral.sup_tight_any (companion paper)
- RadialGeneral.gaussianProcess_linear (companion paper)
- RadialGeneral.rank_energy_tail (companion paper)
- RadialGeneral.radial_coupling_bound (companion paper)
- RadialGeneral.radial_coupling (companion paper)
- RadialGeneral.radialFactor_eq_paper (companion paper)
- RadialGeneral.radial_conditioning (companion paper)
- RadialGeneral.blDistance_le_of_coupling (companion paper)
- RadialGeneral.radial_conditioning_bl (companion paper)
- RadialGeneral.statisticMap_measurable (companion paper)
- RadialGeneral.primaryKernel_apply (companion paper)
- RadialGeneral.referenceKernel_apply (companion paper)
- RadialGeneral.radial_statistic_identity (companion paper)
- RadialGeneral.reference_statistic_identity (companion paper)
- RadialGeneral.rank_energy_converges (companion paper)
- RadialGeneral.ratio_converges (companion paper)
- RadialGeneral.radial_scale_calibration_of_ratio (companion paper)
- RadialGeneral.radial_scale_calibration (companion paper)
- RadialGeneral.blClass_nonempty (companion paper)
- RadialGeneral.bl_integrable (companion paper)
- RadialGeneral.bl_integral_abs_le (companion paper)
- RadialGeneral.bl_bddAbove (companion paper)
- RadialGeneral.le_blDistance (companion paper)
- RadialGeneral.blDistance_nonneg (companion paper)
- RadialGeneral.blDistance_triangle (companion paper)
- RadialGeneral.blDistance_map_le (companion paper)
- RadialGeneral.gram_posSemidef (companion paper)
- RadialGeneral.linear_gaussian_law (companion paper)
- RadialGeneral.normal_tight (companion paper)
- RadialGeneral.mulVec_norm_le (companion paper)
- RadialGeneral.centered_bl_continuity (companion paper)
- RadialGeneral.converges_const (companion paper)
- RadialGeneral.converges_finset_sum (companion paper)
- RadialGeneral.converges_mul_const (companion paper)
- RadialGeneral.converges_unique (companion paper)
- RadialGeneral.converges_nonneg (companion paper)
- RadialGeneral.posSemidef_of_converges (companion paper)
- RadialGeneral.curryMap_lipschitz (companion paper)
- RadialGeneral.curryMap_measurable (companion paper)
- RadialGeneral.sym_dotProduct (companion paper)
- RadialGeneral.gaussianProcess_eq (companion paper)
- RadialGeneral.processMatrix_gram (companion paper)
- RadialGeneral.gramMatrix_posSemidef (companion paper)
- RadialGeneral.gaussianProcess_law (companion paper)
- RadialGeneral.mean_close_of_bl (companion paper)
- RadialGeneral.gaussian_fdd_conditional (companion paper)
- RadialGeneral.radial_fdd_conditional (companion paper)
- RadialGeneral.normalized_test (companion paper)
- RadialGeneral.radial_fdd_unconditional (companion paper)
- RadialGeneral.mkIdx_fst (companion paper)
- RadialGeneral.mkIdx_snd (companion paper)
- RadialGeneral.card_pos_of_mem (companion paper)
- RadialGeneral.stackedCdf_bounds (companion paper)
- RadialGeneral.scale_dist_sq (companion paper)
- RadialGeneral.scale_dist_same (companion paper)
- RadialGeneral.scale_dist_ne (companion paper)
- RadialGeneral.scale_totally_bounded (companion paper)
- RadialGeneral.process_smul (companion paper)
- RadialGeneral.scalePath_apply (companion paper)
- RadialGeneral.modulusSet_measurable (companion paper)
- RadialGeneral.radialMark_scaled (companion paper)
- RadialGeneral.kernel_modulus_good (companion paper)
- RadialGeneral.radial_modulus_bound (companion paper)
- RadialGeneral.family_gram_posSemidef (companion paper)
- RadialGeneral.radial_functional_limit (companion paper)
- RadialGeneral.process_sub (companion paper)
- RadialGeneral.scalePath_dist_le (companion paper)
- RadialGeneral.scalePath_continuous (companion paper)
- RadialGeneral.family_gaussian_law (companion paper)
- RadialGeneral.gaussian_modulus_good (companion paper)
- RadialGeneral.secondary_bl_good (companion paper)
- RadialGeneral.radial_secondary_functional (companion paper)

### NestedSmooth statistic limits (six modules)

`thm:nested-smooth`, statistic level. `NestedSmooth.nested_statistics_limit`: the
observed-grid KS and raw-measure root-CvM statistics converge in law jointly over
the finite scale set to the supremum and the root integral against the raw limiting
ordering law of the limit process, and the conditional law of the secondary
statistics converges to the same law in bounded-Lipschitz distance in probability
(`fittedRawCdf_uniform`, `rawCdf_continuous`, `rawCdf_strictMono`,
`RadialGeneral.radial_statistics_limit`). `nested_statistics_continuous`: with β ≠ 0
(as assumed in eq. nested-model) every limiting marginal is atomless, has a
continuous cdf and is not a point mass (`atomless_of_conditional_limit`,
`grid_anticoncentration`, `nested_kernel_pos`; `popKernel_beta_zero` shows the
kernel vanishes at β = 0). `nested_minp_calibration`: fixed-B limit with the
min-p bounds, the exact single-scale limit ⌊α(B+1)⌋/(B+1), and P(p̂ ≤ α) → α for
every B_n → ∞.

- RadialGeneral.radial_primary_equicontinuity (companion paper)
- RadialGeneral.radial_secondary_modulus (companion paper)
- RadialGeneral.radial_secondary_norm_bound (companion paper)
- RadialGeneral.section'_apply (companion paper)
- RadialGeneral.section'_sub (companion paper)
- RadialGeneral.ksLim_lipschitz (companion paper)
- RadialGeneral.sq_integral_abs_le (companion paper)
- RadialGeneral.root_l2_le (companion paper)
- RadialGeneral.cvmCore_nonneg (companion paper)
- RadialGeneral.cvmCore_le (companion paper)
- RadialGeneral.cvmLim_bdd (companion paper)
- RadialGeneral.cvmLim_eq (companion paper)
- RadialGeneral.cvmLim_lipschitz (companion paper)
- RadialGeneral.statLim_coord_lipschitz (companion paper)
- RadialGeneral.statLim_lipschitz (companion paper)
- RadialGeneral.ks_approx (companion paper)
- RadialGeneral.abs_sqrt_sub_sqrt_le (companion paper)
- RadialGeneral.cvm_approx (companion paper)
- RadialGeneral.primary_stat_transfer (companion paper)
- RadialGeneral.conditional_stat_transfer (companion paper)
- RadialGeneral.norm_tight_of_weak (companion paper)
- RadialGeneral.tendsto_of_eventually_lt (companion paper)
- RadialGeneral.ks_primary_approx (companion paper)
- RadialGeneral.cvm_primary_approx (companion paper)
- RadialGeneral.ks_secondary_approx (companion paper)
- RadialGeneral.cvm_secondary_approx (companion paper)
- RadialGeneral.radial_statistics_limit (companion paper)

### DenseCrossed* (thirty-eight modules)

`lem:crossed-fit` and `thm:dense-crossed` (dense two-way crossing with a two-point
within-cell contrast, `m, k → ∞` at arbitrary relative rates, actual global ML or
REML fits). `lem:crossed-fit`: `DenseCrossedFit.gls_exact`, `gls_estimates`
(α̂ = Ȳ, β̂ = n⁻¹sᵀy for every feasible covariance), `crossed_ml_bounds` (eq.
crossed-ml-bounds on the interior event, by coordinatewise monotonicity of the
profiled objective), `DenseCrossedREMLInterior.crossed_reml_interior`,
`DenseCrossedFit.crossed_reml_formulas`, `DenseCrossedFitAsymptotics.event_probability`,
`ml_bounds_probability`, `reml_formulas_probability`, `fit_consistency`,
`interior_probability`, existence `DenseCrossedFitExistence.global_fit_exists`,
`DenseCrossedFitExistenceProb.fit_exists_probability`, sufficiency
`DenseCrossedSufficiency.objective_summary`, `global_summary`,
`ordering_depends_on_summary`, marks `DenseCrossedFit.O_marks`, `O_secondary`,
`DenseCrossedProjection.noise_eq`. `thm:dense-crossed` (i):
`DenseCrossedCalibration.dense_crossed_calibration` (O, O_U, O_V; indicator, fixed
and relative columns; KS or root CvM; conditional kernel and both RankValid
conclusions; (PN) derived in `DenseCrossedPN.ordering_nondegenerate`);
`DenseCrossedFProcess.fitted_F_path_zero`, `feasible_F_statistic_zero` (F ≡ 0).
(ii) process limits: `DenseCrossedProcessLimit.dense_crossed_process_limit` (jointly
across O, O_U, O_V and finitely many fixed finite scales: tight centred Gaussian
limit with kernel eq. crossed-kernel, primary weak convergence and conditional
secondary bounded-Lipschitz convergence in probability), `limKernel_diag_pos`;
ingredients `DenseCrossedRadial.fitted_radial_coupling`,
`DenseCrossedKernel.kernel_identity`, `DenseCrossedKernelLimit.kernel_converges`,
`DenseCrossedIndicatorKernel.fitted_kernel_converges_G`,
`DenseCrossedKernelForm.crossedKernel_eq`, `DenseCrossedUniformCDF.fitted_cdf_uniform`,
`DenseCrossedModulus.uniform_path_modulus`,
`DenseCrossedLimitConstruction.exists_gaussian_limit`,
`DenseCrossedTransfer.conditional_transfer_seq`, `DenseCrossedPrimary.primary_limit`.


### DenseCrossed process and statistic limits (eighteen modules)

`thm:dense-crossed` (ii), remaining parts. Indicator and mixed indicator/fixed
columns: `DenseCrossedIndicatorLimit.dense_crossed_process_limit_W` (outer weak
convergence of the primary path, conditional bounded-Lipschitz convergence of the
secondary path, tight Gaussian limit with kernel eq. crossed-kernel; raw and
weighted fitted ordering cdfs converge uniformly, `DenseCrossedRawCDF.fitted_wcdf_uniform`).
Relative scales c/I_n^a: `DenseCrossedRelativeLimit.dense_crossed_process_limit_rel`
(I_n^a →_p I^a, `DenseCrossedRawCDF.orderingInterval_converges`; λ = c/I^a in the
kernel; scale replacement `DenseCrossedRelBound.column_scale_bound`). Statistic
level: `DenseCrossedStatisticLimits.dense_crossed_statistic_limits` (the implemented
grid KS or root-CvM statistic vector converges in law to a law with atomless,
continuous marginals, the conditional law of the reference vector converges to the
same law in probability, and the fixed-B and growing-B min-p conclusions follow;
`DenseCrossedStatBridge.statistic_eq_gridStat`, `DenseCrossedStatAbstract.abstract_statistic_limits`,
`DenseCrossedStatAtom.atomless_of_conditional`) and
`dense_crossed_single_scale` (exact fixed-B limit ⌊α(B+1)⌋/(B+1)).


### MLREMLGeneral* (nine modules)

`prop:ml-reml`, general multi-level case (previously formalised only for the
random-intercept and balanced-crossed instances), and main `thm:ml-main`. Matrix
calculus: `MLREMLGeneralMatrix.invSqrt_expansion` (for V₀, V₁ ⪰ I the second-order
remainder of V ↦ V^{-1/2} is at most (3/8)‖V₁ − V₀‖², through the Sylvester equation,
`norm_le_half_of_sylvester`, `sylv`, `dInvSqrt`), `blup_second_order`;
`MLREMLGeneralFamily.predictor_expansion`, `predictor_relCov_residual`,
`dH_relCov_residual`, `whiteningRemainder_norm_le`. Conditions:
`MLREMLGeneralConditions.projected_V123` ((V1)–(V3) for O_S with u_k = ∂_kH_S e),
`whitened_V123`, `relCov_norm_bounded`, `whitening_expansion_conditions`;
consequences `MLREMLGeneralReplacement.*` ((E3)/(E4), smooth and indicator);
part (b) `MLREMLGeneralBLUP.blup_V123`, `blup_V1'V2'`, `blup_E3_*`, `blup_E4_*`,
`coefficient_rate`. The paper's multi-level model:
`MLREMLGeneralMultilevel.relCov_eq` (V = I + Σ_l Z_l(I⊗D_l(θ))Z_lᵀ),
`contribution_LS_eq`, `family_conditions`; paper-form statements
`MLREMLGeneralProposition.ml_reml_a_*`, `ml_reml_b_*`. Main Theorem 3:
`MLREMLGeneralMain.ml_main_projected_smooth`, `ml_main_whitened_smooth`,
`ml_main_whitened_indicator` (under (D_{1/2})), `ml_main_projected_indicator`
(under (B) and (D_{1/4})), and the `*_localized` variants under (O3-L).

- `ResidualProcesses.MLREMLGeneralMatrix.isHermitian_of_transpose`
- `ResidualProcesses.MLREMLGeneralMatrix.transpose_of_isHermitian`
- `ResidualProcesses.MLREMLGeneralMatrix.geOne_isUnit`
- `ResidualProcesses.MLREMLGeneralMatrix.geOne_det`
- `ResidualProcesses.MLREMLGeneralMatrix.geOne_inv_norm`
- `ResidualProcesses.MLREMLGeneralMatrix.geOne_mul_inv`
- `ResidualProcesses.MLREMLGeneralMatrix.geOne_inv_mul`
- `ResidualProcesses.MLREMLGeneralMatrix.one_le_norm_of_geOne`
- `ResidualProcesses.MLREMLGeneralMatrix.eigvec_dot_self`
- `ResidualProcesses.MLREMLGeneralMatrix.eigenvalue_ge`
- `ResidualProcesses.MLREMLGeneralMatrix.norm_le_half_of_sylvester`
- `ResidualProcesses.MLREMLGeneralMatrix.sylvCore_add`
- `ResidualProcesses.MLREMLGeneralMatrix.sylvCore_smul`
- `ResidualProcesses.MLREMLGeneralMatrix.sylvCore_spec`
- `ResidualProcesses.MLREMLGeneralMatrix.sylvCore_transpose`
- `ResidualProcesses.MLREMLGeneralMatrix.eigU_transpose_mul`
- `ResidualProcesses.MLREMLGeneralMatrix.eigU_mul_transpose`
- `ResidualProcesses.MLREMLGeneralMatrix.eig_spectral`
- `ResidualProcesses.MLREMLGeneralMatrix.sylv_apply`
- `ResidualProcesses.MLREMLGeneralMatrix.sylv_spec`
- `ResidualProcesses.MLREMLGeneralMatrix.sylv_transpose`
- `ResidualProcesses.MLREMLGeneralMatrix.sylv_norm`
- `ResidualProcesses.MLREMLGeneralMatrix.sqrt_mul_sqrt`
- `ResidualProcesses.MLREMLGeneralMatrix.sqrt_transpose`
- `ResidualProcesses.MLREMLGeneralMatrix.geOne_sqrt`
- `ResidualProcesses.MLREMLGeneralMatrix.invSqrt_mul_sqrt`
- `ResidualProcesses.MLREMLGeneralMatrix.sqrt_mul_invSqrt`
- `ResidualProcesses.MLREMLGeneralMatrix.invSqrt_norm`
- `ResidualProcesses.MLREMLGeneralMatrix.invSqrt_transpose`
- `ResidualProcesses.MLREMLGeneralMatrix.invSqrt_sandwich`
- `ResidualProcesses.MLREMLGeneralMatrix.invSqrt_eq_whitening`
- `ResidualProcesses.MLREMLGeneralMatrix.dInvSqrt_apply`
- `ResidualProcesses.MLREMLGeneralMatrix.dInvSqrt_norm`
- `ResidualProcesses.MLREMLGeneralMatrix.norm_mul3_le`
- `ResidualProcesses.MLREMLGeneralMatrix.invSqrt_expansion`
- `ResidualProcesses.MLREMLGeneralMatrix.inv_sub_inv`
- `ResidualProcesses.MLREMLGeneralMatrix.blup_sub`
- `ResidualProcesses.MLREMLGeneralMatrix.blup_second_order`
- `ResidualProcesses.MLREMLGeneralMatrix.blup_sub_norm`
- `ResidualProcesses.MLREMLGeneralMatrix.blup_second_order_norm`
- `ResidualProcesses.MLREMLGeneralMatrix.sum_sq_mulVec_le`
- `ResidualProcesses.MLREMLGeneralMatrix.sum_sq_mulVec_le_of_norm_le`
- `ResidualProcesses.MLREMLGeneralMatrix.norm_le_of_sum_sq`
- `ResidualProcesses.MLREMLGeneralMatrix.opNorm_transpose`
- `ResidualProcesses.MLREMLGeneralMatrix.norm_sq_le_of_mul_transpose`
- `ResidualProcesses.MLREMLGeneralMatrix.norm_le_of_quad_transpose`
- `ResidualProcesses.MLREMLGeneralFamily.lam_transpose`
- `ResidualProcesses.MLREMLGeneralFamily.contribution_transpose`
- `ResidualProcesses.MLREMLGeneralFamily.relCov_transpose`
- `ResidualProcesses.MLREMLGeneralFamily.contribution_lam`
- `ResidualProcesses.MLREMLGeneralFamily.contribution_lam_sub`
- `ResidualProcesses.MLREMLGeneralFamily.relCov_lam_sub`
- `ResidualProcesses.MLREMLGeneralFamily.geOne_relCov`
- `ResidualProcesses.MLREMLGeneralFamily.relCov_posSemidef`
- `ResidualProcesses.MLREMLGeneralFamily.norm_one_le`
- `ResidualProcesses.MLREMLGeneralFamily.norm_sum_smul_le`
- `ResidualProcesses.MLREMLGeneralFamily.norm_contribution_lam_le`
- `ResidualProcesses.MLREMLGeneralFamily.norm_relCov_le`
- `ResidualProcesses.MLREMLGeneralFamily.norm_relCov_sub_le`
- `ResidualProcesses.MLREMLGeneralFamily.norm_contribution_sub_le`
- `ResidualProcesses.MLREMLGeneralFamily.norm_predictor_le`
- `ResidualProcesses.MLREMLGeneralFamily.norm_dH_le`
- `ResidualProcesses.MLREMLGeneralFamily.dV_transpose`
- `ResidualProcesses.MLREMLGeneralFamily.norm_dW_le`
- `ResidualProcesses.MLREMLGeneralFamily.sum_smul_dH`
- `ResidualProcesses.MLREMLGeneralFamily.predictor_expansion`
- `ResidualProcesses.MLREMLGeneralFamily.contribution_mul_residual`
- `ResidualProcesses.MLREMLGeneralFamily.residual_mul_contribution`
- `ResidualProcesses.MLREMLGeneralFamily.relCov_mul_residual`
- `ResidualProcesses.MLREMLGeneralFamily.residual_mul_relCov`
- `ResidualProcesses.MLREMLGeneralFamily.predictor_relCov_residual`
- `ResidualProcesses.MLREMLGeneralFamily.dH_relCov_residual`
- `ResidualProcesses.MLREMLGeneralFamily.sum_smul_dW`
- `ResidualProcesses.MLREMLGeneralFamily.whiteningRemainder_eq`
- `ResidualProcesses.MLREMLGeneralFamily.whiteningRemainder_norm_le`
- `ResidualProcesses.MLREMLGeneralFamily.whiteningRemainder_norm_crude`
- `ResidualProcesses.MLREMLGeneralProbability.contraction_of_norm_le_one`
- `ResidualProcesses.MLREMLGeneralProbability.norm_smul_inv_le_one`
- `ResidualProcesses.MLREMLGeneralProbability.linear_images_indep`
- `ResidualProcesses.MLREMLGeneralProbability.inv_sum_sq_mulVec_bounded`
- `ResidualProcesses.MLREMLGeneralProbability.quarter_max_mulVec_bounded`
- `ResidualProcesses.MLREMLGeneralProbability.indicatorProcess_right_continuous`
- `ResidualProcesses.MLREMLGeneralProbability.indicator_sup_event_measurable`
- `ResidualProcesses.MLREMLGeneralProbability.oracle_indicator_bounded_indep`
- `ResidualProcesses.MLREMLGeneralProbability.oracle_smooth_bounded_indep`
- `ResidualProcesses.MLREMLGeneralConditions.l2_mulVec_le_opNorm`
- `ResidualProcesses.MLREMLGeneralConditions.l2_neg`
- `ResidualProcesses.MLREMLGeneralConditions.l2_sq_eq`
- `ResidualProcesses.MLREMLGeneralConditions.design_l2_le`
- `ResidualProcesses.MLREMLGeneralConditions.design_sum_sq_le'`
- `ResidualProcesses.MLREMLGeneralConditions.mat_design_sum_sq_le`
- `ResidualProcesses.MLREMLGeneralConditions.sum_abs_le_card_mul_norm`
- `ResidualProcesses.MLREMLGeneralConditions.bounded_sqrt_sum_abs`
- `ResidualProcesses.MLREMLGeneralConditions.stack_mul`
- `ResidualProcesses.MLREMLGeneralConditions.stack_mulVec`
- `ResidualProcesses.MLREMLGeneralConditions.sqrt_factor_norm_le`
- `ResidualProcesses.MLREMLGeneralConditions.projected_contraction`
- `ResidualProcesses.MLREMLGeneralConditions.whitened_contraction`
- `ResidualProcesses.MLREMLGeneralConditions.projected_V123`
- `ResidualProcesses.MLREMLGeneralConditions.relCov_norm_bounded`
- `ResidualProcesses.MLREMLGeneralConditions.whitened_V123`
- `ResidualProcesses.MLREMLGeneralConditions.small_of_zero_off`
- `ResidualProcesses.MLREMLGeneralConditions.whitening_expansion_conditions`
- `ResidualProcesses.MLREMLGeneralReplacement.small_of_root_n`
- `ResidualProcesses.MLREMLGeneralReplacement.scale_ratio_small`
- `ResidualProcesses.MLREMLGeneralReplacement.band_half_prob`
- `ResidualProcesses.MLREMLGeneralReplacement.projected_E3_smooth`
- `ResidualProcesses.MLREMLGeneralReplacement.whitened_E3_smooth`
- `ResidualProcesses.MLREMLGeneralReplacement.whitened_E3_indicator`
- `ResidualProcesses.MLREMLGeneralReplacement.whitened_E4_smooth`
- `ResidualProcesses.MLREMLGeneralReplacement.whitened_E4_indicator`
- `ResidualProcesses.MLREMLGeneralReplacement.projected_marks`
- `ResidualProcesses.MLREMLGeneralReplacement.projected_E4_smooth_of_E3`
- `ResidualProcesses.MLREMLGeneralReplacement.projected_E4_indicator_of_E3`
- `ResidualProcesses.MLREMLGeneralReplacement.projected_E4_smooth`
- `ResidualProcesses.MLREMLGeneralBLUP.sum_smul_mulVec`
- `ResidualProcesses.MLREMLGeneralBLUP.A_relCov_residual`
- `ResidualProcesses.MLREMLGeneralBLUP.abs_mul_apply_le`
- `ResidualProcesses.MLREMLGeneralBLUP.stacked_indep`
- `ResidualProcesses.MLREMLGeneralBLUP.blup_V123`
- `ResidualProcesses.MLREMLGeneralBLUP.affine_dot`
- `ResidualProcesses.MLREMLGeneralBLUP.blup_V1'V2'`
- `ResidualProcesses.MLREMLGeneralBLUP.blup_E3_smooth`
- `ResidualProcesses.MLREMLGeneralBLUP.blup_E3_indicator`
- `ResidualProcesses.MLREMLGeneralBLUP.blup_E4_smooth`
- `ResidualProcesses.MLREMLGeneralBLUP.blup_E4_indicator`
- `ResidualProcesses.MLREMLGeneralBLUP.whitened_E4_smooth_of_expansion`
- `ResidualProcesses.MLREMLGeneralBLUP.whitened_E4_indicator_of_expansion`
- `ResidualProcesses.MLREMLGeneralBLUP.coefficient_rate`
- `ResidualProcesses.MLREMLGeneralBLUP.projected_E3_indicator_of_B`
- `ResidualProcesses.MLREMLGeneralBLUP.projected_E4_indicator_of_B`
- `ResidualProcesses.MLREMLGeneralMultilevel.blockDiagonal'_mulVec_apply`
- `ResidualProcesses.MLREMLGeneralMultilevel.blockDiagonal_mulVec_apply`
- `ResidualProcesses.MLREMLGeneralMultilevel.blockCov_add`
- `ResidualProcesses.MLREMLGeneralMultilevel.blockCov_smul`
- `ResidualProcesses.MLREMLGeneralMultilevel.blockCov_transpose`
- `ResidualProcesses.MLREMLGeneralMultilevel.blockCov_bilinear`
- `ResidualProcesses.MLREMLGeneralMultilevel.concat_transpose_mulVec`
- `ResidualProcesses.MLREMLGeneralMultilevel.concat_quad`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.ebound_nonneg`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.Dθ_transpose`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.lam_L`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.lam_LS`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.L_transpose`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.LS_transpose`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.contribution_blockCov_norm`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.L_norm`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.LS_norm`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.lam_posSemidef`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.relCov_eq`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.contribution_LS_eq`
- `ResidualProcesses.MLREMLGeneralMultilevel.MultilevelDesign.family_conditions`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_projected_V123`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_V123`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_covariance_bounded`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitening_expansion`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_projected_smooth`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_smooth`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_whitened_indicator`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_a_projected_indicator`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_b_projected_V123`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_b_projected_V1'V2'`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_b_projected_smooth`
- `ResidualProcesses.MLREMLGeneralProposition.ml_reml_b_projected_indicator`

### MLREMLGeneralMainO1

Main `thm:ml-main` for finite λ under Condition D in the main-text form (O1)–(O2):
`MLREMLGeneralMainO1.ml_main_projected_smooth_O1` and `ml_main_whitened_smooth_O1`
compose `SmoothCDFRegularity.smooth_ordering_implies_localization` ((O1) ⇒ (O3-L),
`prop:O3-sufficient`(d)) with the localized main theorems through
`localized_package` and the metric copies `MetricCopy`; no (O3)/(O3-L) premise.


### NonGaussianCLT* (eight modules)

`lem:weighted-clt` and supporting probability for non-Gaussian observation errors.
`NonGaussianCLT.tendstoInDistribution_weighted_sum` (triangular weighted CLT for
independent coordinates with a common centred law of unit variance, ∑a² → 1,
max|a| → 0; via characteristic functions and Lévy continuity), variants
`_gaussianReal`, `_of_variance`, `_div`; multivariate `tendstoInDistribution_weighted_sum_inner`,
`_inner_of_norm`, `_euclidean` (Cramér–Wold for varying laws); finitely many coordinate
laws `tendstoInDistribution_weighted_sum_finite_laws`, `_of_variance`; Slutsky for
triangular laws `tendstoInDistribution_div_of_tendsto_one`, `_of_converges_one`,
`tendstoInDistribution_of_small_sub`; energy LLN `energy_quadratic_form_lln`,
`energy_quadratic_form_small`, `energy_quad_variance_bound`; studentized forms
`tendstoInDistribution_weighted_sum_div_estimated`,
`tendstoInDistribution_weighted_sum_div_sqrt_energy`; chi-square and F-ratio limits
`tendstoInDistribution_sum_sq_projections`, `tendstoInDistribution_projected_energy_ratio`.


### NonGaussianScalarF* (seven modules)

`thm:non-gaussian-F`. Errors with independent coordinates of a common law μ (mean 0,
variance σ² > 0), random effects of any law. The fitted F rank equals the scalar
contrast experiment up to the probability of a zero fitted slope
(`NonGaussianScalarFCrossed.probability_approx`); aᵀy = aᵀε (`numerator_eq`,
`contrast_eq`); the slope is β₁ plus the OLS error of ε (`slope_eq`); convergence in
distribution of the contrast gives the cdf input of `ScalarFLimits`
(`NonGaussianScalarFCdf.abs_uniform`, `coupling_uniform`, `quotient_uniform`). Nested
design (`cor:nested-blindness`, F part), from the error law with finite fourth moment
and any subject-effect law, actual global ML/REML: `NonGaussianScalarFIID.nested_columns_fixed_level_iid`,
`nested_columns_growing_level_iid` (noise consistency `NonGaussianScalarFNested.noise_consistency`,
`NonGaussianScalarFIID.nested_energy`). Crossed three-point design (`cor:crossed-F`) with any
cell-constant effects and the (OC) null: `crossed_columns_fixed_level`,
`crossed_columns_growing_level`, `oc_null_columns_fixed_level`, `oc_null_columns_growing_level`
under σ̂² →_p σ²; additive crossed intercepts with ML/REML noise consistency from
explicit energy inputs: `NonGaussianScalarFCrossedEnergy.crossed_additive_columns_fixed_level`,
`crossed_additive_columns_growing_level`, `NonGaussianScalarFCrossedNoise.crossed_noise`.
Contrast and slope limits: `NonGaussianScalarFIID.oracle_tendsto`, `slope_zero_vanishes`.
Consistency against divergent contrasts: `NonGaussianScalarFPower.consistency_fixed`,
`consistency_growing`.


### NonGaussianScalarF completions (two modules)

`thm:non-gaussian-F`, completions. Omitted crossed intercept null (τ = 0) with growing
row count, from the error law with finite fourth moment, any row-effect law and actual
global one-level ML/REML: `NonGaussianScalarFOCNoise.noise_consistency`, `oc_energy`,
`oc_null_columns_fixed_level_iid`, `oc_null_columns_growing_level_iid`. Crossed additive
intercepts with an atomless error law: almost-sure positive residual energy
(`NonGaussianScalarFCrossedIID.linear_form_null`, `crossed_energy_pos`) and
`crossed_additive_columns_fixed_level_atomless`, `crossed_additive_columns_growing_level_atomless`
under the remaining factor-cost input.


### NonGaussianScalarFCrossedCost

`thm:non-gaussian-F` (b), crossed design with actual ML/REML: the factor-cost input is
derived (`NonGaussianScalarFCrossedCost.crossed_cost_small`, `factor_energy_le`,
`factor_error_small`, `intercept_small`), giving
`crossed_additive_columns_fixed_level_iid` and `crossed_additive_columns_growing_level_iid`
from an atomless error law with finite fourth moment, additive crossed intercepts of any
law with average square bounded in probability, a nontrivial residual block and global fits.


### NonGaussianOrdering* (four modules)

Indicator ordering replacement (E3) under sub-exponential marks. Bernstein inequality
for weighted sums of independent coordinates (`NonGaussianOrderingBernstein.BernsteinMGF`,
`mgf_weighted_sum_le`, `bernstein_weighted_sum`); finite exponential moments imply the
Bernstein condition (`bernsteinMGF_of_integrable_exp_abs`), and centred exponential-family
laws satisfy it (`exists_bernsteinMGF_centred_tilted`). Affine replacement with marks Γη
of independent sub-exponential coordinates under the band condition of `thm:ordering-affine`:
`NonGaussianOrderingAffine.ordering_replacement_indicator_affine_subexp` (`_of_count`,
`_exp_moment`, `_exp_family`, and the Gaussian special case `_gaussian`); the F process with
any estimator `d` with √n d = O_p(1) under (D_{1/2}):
`NonGaussianOrderingLinear.ordering_replacement_indicator_F_subexp`,
`ordering_replacement_indicator_linear_subexp`; the remainder corollary
`NonGaussianOrderingRemainder.ordering_replacement_indicator_remainder_subexp`.


### NonGaussianReplacement* (five modules)

Conditions (E2)–(E4) of `thm:estimated` for the F process under non-Gaussian marks
(independent coordinates of a common centred law with unit variance and finite fourth
moment, rectangular contraction Γ). Fourth-moment tails
(`NonGaussianReplacement.linear_moments`, `linear_covariance`,
`contraction_coordinate_max_tail`, `weighted_abs_sum_tail`, `sum_sq_tail`,
`quarter_coordinate_max_bounded`, `inv_sqrt_l2_bounded`); supremum-tail inputs
`IndicatorSupTail`, `SmoothSupTail`; (E4) `covariance_replacement_generic_marks`,
`covariance_replacement_smooth_iid`, `covariance_replacement_indicator_iid`; (E3) for finite
λ `ordering_replacement_smooth_iid`; (E2) `joint_E2_linear`, `joint_E2_indicator`,
`joint_E2_smooth`; assembly `estimated_whitened_smooth_iid`,
`estimated_whitened_indicator_iid` through `EstimatedProcesses.estimated_of_oracle_limit`.


### NonGaussianOracle* (seven modules)

`thm:non-gaussian-F-general` (a): oracle F processes under non-Gaussian errors and random
effects. Fourth moments of linear forms (`NonGaussianOracle.fourth_moment_weighted_sum_le`),
dyadic-chaining maximal inequalities for partial sums (`partial_sum_modulus`,
`partial_sum_maximal_scaled`), the sorted partial-sum representation of indicator processes
(`indicator_process_eq_sorted`, `sorted_increment_moment`, `whitened_metric_sq`),
asymptotic equicontinuity (`oracle_equicontinuity`) and the supremum tail (`oracle_sup_tail`);
multivariate CLT with finitely many laws for varying measures
(`tendstoInDistribution_inner_finite_laws`, `linear_finite_limit`,
`scaled_negligible_of_column_l1`). Limits: `nongaussian_oracle_whitened_indicator_limit`
(`_of_negligible`, `_iid`), `nongaussian_oracle_indicator_limit`,
`nongaussian_oracle_whitened_smooth_limit`, `nongaussian_oracle_smooth_limit`
(`smooth_layer_cake`, `smooth_oracle_equicontinuity`, `smooth_oracle_sup_tail`), and the
mixed-model forms `nongaussian_lmm_whitened_indicator_limit`, `_smooth_limit`
(`whitening_factor_gram`, `whitened_marks_eq`).


### NonGaussianFComplete

`thm:non-gaussian-F-general` (b), end to end. Supremum tails from moments
(`NonGaussianFComplete.indicatorSupTail_of_moments`, `smoothSupTail_of_moments`,
`memLp_four_of_integrable_exp_abs`); the joint Gaussian limit of the process and the linear
estimator term on ℓ∞(I ⊕ q) (`joint_functional_limit`, `joint_limit_linear`,
`joint_limit_indicator`, `joint_limit_smooth`); the estimated F process under model-level
hypotheses: `estimated_whitened_smooth_complete` (finite λ, finite fourth moment) and
`estimated_whitened_indicator_complete` (indicators, finite exponential moment, (D_{1/2})).


### NonGaussianOrderingRect and NonGaussianFCompleteRect

`thm:non-gaussian-F-general` (b), indicator weights in the mixed model: rectangular
contractions and coordinate laws from a finite family. Sub-exponential affine indicator
replacement for rectangular Γ (`NonGaussianOrderingRect.ordering_replacement_indicator_affine_subexp_rect`,
`ordering_replacement_indicator_affine_exp_family_rect`, `bernsteinMGF_family`); bounds for
independent coordinates (`NonGaussianFCompleteRect.coordinate_max_bounded_indep`,
`inv_sqrt_l2_bounded_indep`, `oracle_bounded_indicator_indep`), (E4)
`covariance_replacement_indicator_of_bounds`, the joint limit `joint_limit_indicator_fam`,
and `estimated_whitened_indicator_complete_rect` (R = σSη with rectangular S, K ≤ C·N,
finitely many centred laws with a finite exponential moment, (D_{1/2})).


### NonGaussianReplacementFamily and NonGaussianFCompleteFamily

`thm:non-gaussian-F-general` (b), smooth weights in the mixed model with coordinate laws from
a finite family and fourth moments only: stochastic bounds for independent coordinates
(`NonGaussianReplacementFamily.smooth_oracle_bounded_indep`, `quarter_coordinate_max_bounded_indep`),
(E3) and (E4) from these bounds (`ordering_replacement_smooth_of_bounds`,
`covariance_replacement_smooth_of_bounds`, `multiplier_path_bounded_of`), the joint limit
`NonGaussianFCompleteFamily.joint_limit_smooth_fam`, and `estimated_whitened_smooth_complete_fam`.


### Projected indicator processes under non-Gaussian errors (11 October 2026)

#### NonGaussianProjectedOracle* (sixteen modules)

`thm:non-gaussian-projected` (a): the oracle limit of the projected indicator process with marks
Rε/σ in nested random-intercept fits, for every O_S. Conditioning on the within-group multisets is
averaging over block permutations (`NonGaussianProjectedOracleBase.law_comp_perm`); moments of linear
permutation statistics (`NonGaussianProjectedOraclePerm.permAvg_linear_mul`,
`permAvg_linear_fourth_le`, `permAvg_block_fourth_le`, exchangeable pairs); independent groups
(`NonGaussianProjectedOracleGroups.blockAvg_sum_moments`); the sample-variance law of large numbers
under the growth conditions (`NonGaussianProjectedOracleVariance.sampleVar_weighted_tendsto`); the
conditional characteristic function and the finite-dimensional mixture limit
(`NonGaussianProjectedOracleCharFun.blockAvgC_exp_linear_sub_le`, `NonGaussianProjectedOracleFdd.core_fdd_limit`,
`NonGaussianProjectedOracleLevy.tendstoInDistribution_mixedFamily_of_charFun`); level-summed dyadic
chaining and tightness (`NonGaussianProjectedOracleChain.level_sum_modulus`,
`NonGaussianProjectedOracleTight.core_tightness`); the main theorems
`NonGaussianProjectedOracle.nongaussian_projected_core_limit`,
`nongaussian_projected_oracle_indicator_limit` and, for X = [ZH, X_W] with bounded rows and a Gram
bound, `NonGaussianProjectedOracleWithin.nongaussian_projected_oracle_indicator_limit_within`; (O3)
from uniform convergence of the ordering cdf (`NonGaussianProjectedOracleO3.o3_of_uniform_in_probability`).

- NonGaussianProjectedOracle.blockPerm_apply (companion paper)
- NonGaussianProjectedOracle.blockPerm_fiber (companion paper)
- NonGaussianProjectedOracle.grp_blockPerm (companion paper)
- NonGaussianProjectedOracle.blockSum_comp (companion paper)
- NonGaussianProjectedOracle.blockMean_comp (companion paper)
- NonGaussianProjectedOracle.withinDev_comp (companion paper)
- NonGaussianProjectedOracle.block_sum_withinDev (companion paper)
- NonGaussianProjectedOracle.blockAvg_prod (companion paper)
- NonGaussianProjectedOracle.blockAvg_mono (companion paper)
- NonGaussianProjectedOracle.blockAvg_const (companion paper)
- NonGaussianProjectedOracle.blockAvg_add (companion paper)
- NonGaussianProjectedOracle.blockAvg_sum (companion paper)
- NonGaussianProjectedOracle.blockAvg_smul (companion paper)
- NonGaussianProjectedOracle.blockAvg_nonneg (companion paper)
- NonGaussianProjectedOracle.measurable_comp_perm (companion paper)
- NonGaussianProjectedOracle.pi_map_comp_perm (companion paper)
- NonGaussianProjectedOracle.law_comp_perm (companion paper)
- NonGaussianProjectedOracle.perm_card_pos (companion paper)
- NonGaussianProjectedOracle.permAvg_add (companion paper)
- NonGaussianProjectedOracle.permAvg_sub (companion paper)
- NonGaussianProjectedOracle.permAvg_const_mul (companion paper)
- NonGaussianProjectedOracle.permAvg_sum (companion paper)
- NonGaussianProjectedOracle.permAvg_mono (companion paper)
- NonGaussianProjectedOracle.permAvg_nonneg (companion paper)
- NonGaussianProjectedOracle.permAvg_const (companion paper)
- NonGaussianProjectedOracle.permAvg_mul_right (companion paper)
- NonGaussianProjectedOracle.permAvg_apply (companion paper)
- NonGaussianProjectedOracle.permAvg_pair (companion paper)
- NonGaussianProjectedOracle.permAvg_linear (companion paper)
- NonGaussianProjectedOracle.permAvg_linear_mul (companion paper)
- NonGaussianProjectedOracle.sum_exchange_zero (companion paper)
- NonGaussianProjectedOracle.sum_exchange_symm (companion paper)
- NonGaussianProjectedOracle.linear_swap (companion paper)
- NonGaussianProjectedOracle.exchange_fourth_le (companion paper)
- NonGaussianProjectedOracle.exchange_second_eq (companion paper)
- NonGaussianProjectedOracle.linear_swap_sum (companion paper)
- NonGaussianProjectedOracle.linear_swap_sq_sum (companion paper)
- NonGaussianProjectedOracle.permAvg_linear_sq_le (companion paper)
- NonGaussianProjectedOracle.permAvg_linear_fourth_le (companion paper)
- NonGaussianProjectedOracle.sum_pow_four_le (companion paper)
- NonGaussianProjectedOracle.permAvg_block_pow (companion paper)
- NonGaussianProjectedOracle.block_eq_linear (companion paper)
- NonGaussianProjectedOracle.block_swap_term (companion paper)
- NonGaussianProjectedOracle.block_swap_sum (companion paper)
- NonGaussianProjectedOracle.block_swap_sq_sum (companion paper)
- NonGaussianProjectedOracle.all_zero_of_card_le_one (companion paper)
- NonGaussianProjectedOracle.indicator_sum (companion paper)
- NonGaussianProjectedOracle.natCast_mul_sub_one_nonneg (companion paper)
- NonGaussianProjectedOracle.permAvg_block_sq_le (companion paper)
- NonGaussianProjectedOracle.permAvg_block_fourth_le (companion paper)
- NonGaussianProjectedOracle.blockAvg_indep (companion paper)
- NonGaussianProjectedOracle.blockAvg_coord (companion paper)
- NonGaussianProjectedOracle.blockAvg_sum_moments (companion paper)
- NonGaussianProjectedOracle.blockAvg_sum_mul (companion paper)
- NonGaussianProjectedOracle.sum_fiber (companion paper)
- NonGaussianProjectedOracle.sum_comp_blockPerm (companion paper)
- NonGaussianProjectedOracle.withinDev_add_mean (companion paper)
- NonGaussianProjectedOracle.centered_sum_comp_blockPerm (companion paper)
- NonGaussianProjectedOracle.block_sum_comp (companion paper)
- NonGaussianProjectedOracle.card_filter_fiber_sum (companion paper)
- NonGaussianProjectedOracle.sum_filter_fiber (companion paper)
- NonGaussianProjectedOracle.sq_sum_weighted_le (companion paper)
- NonGaussianProjectedOracle.blockAvg_block_fourth_le (companion paper)
- NonGaussianProjectedOracle.level_sum_of_increment_bound (companion paper)
- NonGaussianProjectedOracle.level_sum_modulus_dyadic (companion paper)
- NonGaussianProjectedOracle.level_sum_modulus (companion paper)
- NonGaussianProjectedOracle.withinDev_val_eq (companion paper)
- NonGaussianProjectedOracle.withinSS_nonneg (companion paper)
- NonGaussianProjectedOracle.sampleVar_nonneg (companion paper)
- NonGaussianProjectedOracle.withinSS_eq (companion paper)
- NonGaussianProjectedOracle.quadForm_withinCentringMatrix (companion paper)
- NonGaussianProjectedOracle.trace_withinCentringMatrix (companion paper)
- NonGaussianProjectedOracle.frobenius_withinCentringMatrix (companion paper)
- NonGaussianProjectedOracle.iidCoord_map (companion paper)
- NonGaussianProjectedOracle.iidCoord_iIndepFun (companion paper)
- NonGaussianProjectedOracle.iidCoord_integral (companion paper)
- NonGaussianProjectedOracle.iidCoord_integrable (companion paper)
- NonGaussianProjectedOracle.integral_quadForm_sub_trace (companion paper)
- NonGaussianProjectedOracle.sub_pow_four_le_eight (companion paper)
- NonGaussianProjectedOracle.mean_pow_four_le_mean (companion paper)
- NonGaussianProjectedOracle.sq_integral_abs_le_integral_sq (companion paper)
- NonGaussianProjectedOracle.measurable_withinDev_of_measurable (companion paper)
- NonGaussianProjectedOracle.measurable_withinSS (companion paper)
- NonGaussianProjectedOracle.withinSS_of_card_eq_zero (companion paper)
- NonGaussianProjectedOracle.sampleVar_of_card_le_one (companion paper)
- NonGaussianProjectedOracle.withinDev_pow_four_le_pointwise (companion paper)
- NonGaussianProjectedOracle.withinDev_pow_four_moment (companion paper)
- NonGaussianProjectedOracle.integrable_withinDev_pow_four (companion paper)
- NonGaussianProjectedOracle.integral_withinDev_pow_four_le (companion paper)
- NonGaussianProjectedOracle.integrable_withinSS (companion paper)
- NonGaussianProjectedOracle.integrable_withinSS_sq (companion paper)
- NonGaussianProjectedOracle.integrable_abs_sampleVar (companion paper)
- NonGaussianProjectedOracle.withinGroup_errors (companion paper)
- NonGaussianProjectedOracle.integral_withinSS (companion paper)
- NonGaussianProjectedOracle.integral_withinSS_le (companion paper)
- NonGaussianProjectedOracle.withinSS_centred_sq (companion paper)
- NonGaussianProjectedOracle.integral_withinSS_sq_le (companion paper)
- NonGaussianProjectedOracle.integral_abs_sampleVar_le (companion paper)
- NonGaussianProjectedOracle.integral_abs_sampleVar_le_two (companion paper)
- NonGaussianProjectedOracle.sum_blockCard_eq_card (companion paper)
- NonGaussianProjectedOracle.sum_blockCard_small_eq_card_filter (companion paper)
- NonGaussianProjectedOracle.weighted_sum_abs_sampleVar_le (companion paper)
- NonGaussianProjectedOracle.sampleVar_weighted_tendsto (companion paper)
- NonGaussianProjectedOracle.inner_toLp_pairing (companion paper)
- NonGaussianProjectedOracle.norm_exp_pairing (companion paper)
- NonGaussianProjectedOracle.measurable_exp_pairing (companion paper)
- NonGaussianProjectedOracle.integral_exp_pairing_centeredLaw (companion paper)
- NonGaussianProjectedOracle.integral_exp_mixture (companion paper)
- NonGaussianProjectedOracle.tendstoInDistribution_mixture_of_charFun (companion paper)
- NonGaussianProjectedOracle.tendstoInDistribution_mixedFamily_of_charFun (companion paper)
- NonGaussianProjectedOracle.norm_exp_I_mul_taylor_le (companion paper)
- NonGaussianProjectedOracle.abs_pow_three_le (companion paper)
- NonGaussianProjectedOracle.abs_one_sub_sub_exp_neg_le (companion paper)
- NonGaussianProjectedOracle.norm_permAvgC_le (companion paper)
- NonGaussianProjectedOracle.permAvgC_exp_sub_le (companion paper)
- NonGaussianProjectedOracle.blockAvgC_prod (companion paper)
- NonGaussianProjectedOracle.permAvg_group_sq (companion paper)
- NonGaussianProjectedOracle.blockAvgC_exp_linear_sub_le (companion paper)
- NonGaussianProjectedOracle.sum_mul_blockMean (companion paper)
- NonGaussianProjectedOracle.sum_mul_withinDev_comm (companion paper)
- NonGaussianProjectedOracle.sum_mul_mulVec_comm (companion paper)
- NonGaussianProjectedOracle.group_sum_mulVec_of_annihilates (companion paper)
- NonGaussianProjectedOracle.markVec_group_sum (companion paper)
- NonGaussianProjectedOracle.diag_nonneg_of_proj (companion paper)
- NonGaussianProjectedOracle.mulVec_sq_le_diag (companion paper)
- NonGaussianProjectedOracle.abs_withinDev_le (companion paper)
- NonGaussianProjectedOracle.markVec_abs_le (companion paper)
- NonGaussianProjectedOracle.comboVec_abs_le (companion paper)
- NonGaussianProjectedOracle.process_linear_eq (companion paper)
- NonGaussianProjectedOracle.continuous_withinDev (companion paper)
- NonGaussianProjectedOracle.measurable_withinDev' (companion paper)
- NonGaussianProjectedOracle.continuous_markVec (companion paper)
- NonGaussianProjectedOracle.integral_symm_blockAvgC (companion paper)
- NonGaussianProjectedOracle.measurable_comboVec (companion paper)
- NonGaussianProjectedOracle.measurable_coefVec (companion paper)
- NonGaussianProjectedOracle.coefVec_group_sum (companion paper)
- NonGaussianProjectedOracle.coefVec_abs_le (companion paper)
- NonGaussianProjectedOracle.fdd_charFun_estimate (companion paper)
- NonGaussianProjectedOracle.withinDev_sum (companion paper)
- NonGaussianProjectedOracle.markVec_sum (companion paper)
- NonGaussianProjectedOracle.abs_exp_sub_exp_le_of_nonpos (companion paper)
- NonGaussianProjectedOracle.norm_cexp_half_sub_le (companion paper)
- NonGaussianProjectedOracle.tendsto_integral_cexp_of_measure (companion paper)
- NonGaussianProjectedOracle.fdd_error_le (companion paper)
- NonGaussianProjectedOracle.fdd_variance_compare (companion paper)
- NonGaussianProjectedOracle.measurable_indicatorProcess (companion paper)
- NonGaussianProjectedOracle.quad_empirical_eq (companion paper)
- NonGaussianProjectedOracle.core_fdd_limit (companion paper)
- NonGaussianProjectedOracle.design_eq_mean_add_withinDev (companion paper)
- NonGaussianProjectedOracle.withinDev_dot (companion paper)
- NonGaussianProjectedOracle.withinDev_group_sum (companion paper)
- NonGaussianProjectedOracle.design_group_sum_eq (companion paper)
- NonGaussianProjectedOracle.design_transpose_withinDev (companion paper)
- NonGaussianProjectedOracle.design_blockMean_mem_range (companion paper)
- NonGaussianProjectedOracle.design_residual_eq_withinDev (companion paper)
- NonGaussianProjectedOracle.withinFixedProjection_transpose (companion paper)
- NonGaussianProjectedOracle.withinFixedProjection_idempotent (companion paper)
- NonGaussianProjectedOracle.withinFixedProjection_group (companion paper)
- NonGaussianProjectedOracle.withinFixedProjection_group_sum (companion paper)
- NonGaussianProjectedOracle.design_noiseProjection_eq (companion paper)
- NonGaussianProjectedOracle.noiseProjection_mulVec_eq (companion paper)
- NonGaussianProjectedOracle.noiseProjection_mulVec_add_Z (companion paper)
- NonGaussianProjectedOracle.predictor_withinDev (companion paper)
- NonGaussianProjectedOracle.design_predictor_blockMean (companion paper)
- NonGaussianProjectedOracle.predictor_comp_blockPerm (companion paper)
- NonGaussianProjectedOracle.design_diag_eq_sum_sq (companion paper)
- NonGaussianProjectedOracle.design_diag_nonneg (companion paper)
- NonGaussianProjectedOracle.design_abs_mulVec_le_sqrt_diag (companion paper)
- NonGaussianProjectedOracle.design_sum_sq_mulVec (companion paper)
- NonGaussianProjectedOracle.withinFixedProjection_diag_nonneg (companion paper)
- NonGaussianProjectedOracle.withinFixedProjection_abs_mulVec_le (companion paper)
- NonGaussianProjectedOracle.design_mul_apply_symm (companion paper)
- NonGaussianProjectedOracle.design_weightedCovariance_apply (companion paper)
- NonGaussianProjectedOracle.weightedCovariance_eq_within (companion paper)
- NonGaussianProjectedOracle.measurableSet_sort_eq (companion paper)
- NonGaussianProjectedOracle.sortedPartialSum_eq_sum (companion paper)
- NonGaussianProjectedOracle.measurable_sortedPartialSum (companion paper)
- NonGaussianProjectedOracle.sorted_sub_eq_block (companion paper)
- NonGaussianProjectedOracle.card_rankBlock_le (companion paper)
- NonGaussianProjectedOracle.blockAvg_sorted_fourth_le (companion paper)
- NonGaussianProjectedOracle.sum_groupPow_div_eq (companion paper)
- NonGaussianProjectedOracle.level_sum_sorted (companion paper)
- NonGaussianProjectedOracle.blockAvg_sorted_modulus_le (companion paper)
- NonGaussianProjectedOracle.measureReal_symm (companion paper)
- NonGaussianProjectedOracle.prob_sorted_modulus_le (companion paper)
- NonGaussianProjectedOracle.prob_W_large (companion paper)
- NonGaussianProjectedOracle.indicatorProcess_smul_sub (companion paper)
- NonGaussianProjectedOracle.sum_threshold_diff_sq (companion paper)
- NonGaussianProjectedOracle.abs_indicatorProcess_sub_le (companion paper)
- NonGaussianProjectedOracle.core_tightness (companion paper)
- NonGaussianProjectedOracle.nongaussian_projected_core_limit (companion paper)
- NonGaussianProjectedOracle.nongaussian_projected_oracle_indicator_limit (companion paper)
- NonGaussianProjectedOracle.leverage_le_of_gram (companion paper)
- NonGaussianProjectedOracle.residualMatrix_fromCols_zero (companion paper)
- NonGaussianProjectedOracle.withinFixedProjection_within (companion paper)
- NonGaussianProjectedOracle.nongaussian_projected_oracle_indicator_limit_within (companion paper)
- NonGaussianProjectedOracle.o3_of_uniform_in_probability (companion paper)

#### NonGaussianProjectedFit* (ten modules)

`thm:non-gaussian-projected` (b)–(c): Hoeffding's bound for sampling without replacement
(`NonGaussianProjectedFitPermutation.perm_mgf_le`, Doob martingale over positions); block
permutations and the averaging bound (`NonGaussianProjectedFitBlocks.block_tail_le`,
`measure_le_of_blockAvg`); indicator ordering replacement by a union bound over affine patterns
(`NonGaussianProjectedFitOrdering.ordering_replacement_block`, `_iid`); ML/REML noise consistency
under fourth moments (`NonGaussianProjectedFitNoise.noise_consistency_iid`); the orthogonal-split
algebra (`NonGaussianProjectedFitAlgebra.noise_response`, `fitted_ordering_response`,
`oracle_ordering_comp`); the fitted process from the oracle limit
(`NonGaussianProjectedFitAssembly.fitted_limit_of_oracle`,
`NonGaussianProjectedFitNested.fitted_projected_indicator_nested`, `_nested_oracle`, and with the
energy-dependent reference `NonGaussianProjectedFitEnergy.fitted_projected_indicator_nested_energy`,
`_energy_oracle`, `_energy_band`); calibration (`NonGaussianProjectedFitCalibration.fitted_ks_calibration`,
`scale_ratio_mlreml`, `NonGaussianProjectedFitMonteCarlo.fitted_ks_mc_calibration`,
`fitted_cvm_pvalue_uniform`, `fitted_cvm_mc_calibration`).

- NonGaussianProjectedFit.uniform_hoeffding (companion paper)
- NonGaussianProjectedFit.sum_perm_succ (companion paper)
- NonGaussianProjectedFit.sum_remaining (companion paper)
- NonGaussianProjectedFit.card_perm_fin (companion paper)
- NonGaussianProjectedFit.perm_mgf_le_of_support (companion paper)
- NonGaussianProjectedFit.permAvg_permCongr (companion paper)
- NonGaussianProjectedFit.exists_equiv_fin_support (companion paper)
- NonGaussianProjectedFit.perm_mgf_le (companion paper)
- NonGaussianProjectedFit.blockPerm_apply (companion paper)
- NonGaussianProjectedFit.blockPerm_fiber (companion paper)
- NonGaussianProjectedFit.grp_blockPerm (companion paper)
- NonGaussianProjectedFit.blockSum_comp (companion paper)
- NonGaussianProjectedFit.blockMean_comp (companion paper)
- NonGaussianProjectedFit.withinDev_comp (companion paper)
- NonGaussianProjectedFit.weighted_withinDev_comp (companion paper)
- NonGaussianProjectedFit.blockAvg_prod (companion paper)
- NonGaussianProjectedFit.blockAvg_mono (companion paper)
- NonGaussianProjectedFit.blockAvg_const (companion paper)
- NonGaussianProjectedFit.blockAvg_add (companion paper)
- NonGaussianProjectedFit.blockAvg_sum (companion paper)
- NonGaussianProjectedFit.blockAvg_nonneg (companion paper)
- NonGaussianProjectedFit.block_mgf_le (companion paper)
- NonGaussianProjectedFit.block_tail_le (companion paper)
- NonGaussianProjectedFit.block_union_tail (companion paper)
- NonGaussianProjectedFit.measurable_comp_perm (companion paper)
- NonGaussianProjectedFit.pi_map_comp_perm (companion paper)
- NonGaussianProjectedFit.law_comp_perm (companion paper)
- NonGaussianProjectedFit.measure_le_of_blockAvg (companion paper)
- NonGaussianProjectedFit.patternVec_abs_le (companion paper)
- NonGaussianProjectedFit.patternVec_sq_of_ne (companion paper)
- NonGaussianProjectedFit.card_support_mul_sq (companion paper)
- NonGaussianProjectedFit.measurable_withinDev (companion paper)
- NonGaussianProjectedFit.badSet_tail_block (companion paper)
- NonGaussianProjectedFit.block_tail_condition (companion paper)
- NonGaussianProjectedFit.ordering_replacement_block (companion paper)
- NonGaussianProjectedFit.tendsto_logsq_rpow (companion paper)
- NonGaussianProjectedFit.max_tail_exp_moment (companion paper)
- NonGaussianProjectedFit.ordering_replacement_block_iid (companion paper)
- NonGaussianProjectedFit.oraclePath_sub_norm_le (companion paper)
- NonGaussianProjectedFit.flips_le_band (companion paper)
- NonGaussianProjectedFit.coord_integral (companion paper)
- NonGaussianProjectedFit.coord_memLp_two (companion paper)
- NonGaussianProjectedFit.coord_covariance_one (companion paper)
- NonGaussianProjectedFit.projected_energy_mean_iid (companion paper)
- NonGaussianProjectedFit.sqNorm_integrable_iid (companion paper)
- NonGaussianProjectedFit.candidate_small_iid (companion paper)
- NonGaussianProjectedFit.noise_energy_converges_iid (companion paper)
- NonGaussianProjectedFit.likelihood_squeeze (companion paper)
- NonGaussianProjectedFit.ml_noise_iid (companion paper)
- NonGaussianProjectedFit.reml_noise_iid (companion paper)
- NonGaussianProjectedFit.noise_consistency_iid (companion paper)
- NonGaussianProjectedFit.scale_ratio_converges (companion paper)
- NonGaussianProjectedFit.sub_withinDev (companion paper)
- NonGaussianProjectedFit.blockMean_add (companion paper)
- NonGaussianProjectedFit.blockMean_smul (companion paper)
- NonGaussianProjectedFit.blockMeanVec_add_smul (companion paper)
- NonGaussianProjectedFit.blockMeanVec_comp (companion paper)
- NonGaussianProjectedFit.withinDev_add_smul (companion paper)
- NonGaussianProjectedFit.block_sum_withinDev (companion paper)
- NonGaussianProjectedFit.transpose_withinDev (companion paper)
- NonGaussianProjectedFit.blockMeanVec_mem_range (companion paper)
- NonGaussianProjectedFit.residual_eq_withinDev (companion paper)
- NonGaussianProjectedFit.withinProjection_symmetric (companion paper)
- NonGaussianProjectedFit.withinProjection_idempotent (companion paper)
- NonGaussianProjectedFit.noise_eq_residual_sub (companion paper)
- NonGaussianProjectedFit.noise_mulVec_eq (companion paper)
- NonGaussianProjectedFit.withinProjection_range (companion paper)
- NonGaussianProjectedFit.fittedOrdering_mul_residual (companion paper)
- NonGaussianProjectedFit.fittedOrdering_decomposition (companion paper)
- NonGaussianProjectedFit.noise_response (companion paper)
- NonGaussianProjectedFit.withinProjection_response (companion paper)
- NonGaussianProjectedFit.fitted_ordering_response (companion paper)
- NonGaussianProjectedFit.blockMeanVec_response_comp (companion paper)
- NonGaussianProjectedFit.withinDev_comp_eq (companion paper)
- NonGaussianProjectedFit.sqNorm_withinDev_comp (companion paper)
- NonGaussianProjectedFit.predictor_mul_residual (companion paper)
- NonGaussianProjectedFit.predictor_blockMean (companion paper)
- NonGaussianProjectedFit.oracle_ordering_comp (companion paper)
- NonGaussianProjectedFit.oraclePath_smul (companion paper)
- NonGaussianProjectedFit.bounded_of_outer_limit (companion paper)
- NonGaussianProjectedFit.fitted_limit_of_oracle (companion paper)
- NonGaussianProjectedFit.fitted_ks_pvalue_uniform (companion paper)
- NonGaussianProjectedFit.small_of_le_off (companion paper)
- NonGaussianProjectedFit.bounded_of_sq_integral_le (companion paper)
- NonGaussianProjectedFit.abs_blockMean_le (companion paper)
- NonGaussianProjectedFit.abs_withinDev_le (companion paper)
- NonGaussianProjectedFit.abs_coord_le_l2 (companion paper)
- NonGaussianProjectedFit.within_energy_bounded (companion paper)
- NonGaussianProjectedFit.sqNorm_mulVec_orthonormal (companion paper)
- NonGaussianProjectedFit.abs_transpose_le_l2 (companion paper)
- NonGaussianProjectedFit.fitted_projected_indicator_block (companion paper)
- NonGaussianProjectedFit.fittedOrderingMap_measurable (companion paper)
- NonGaussianProjectedFit.blockMeanVec_measurable (companion paper)
- NonGaussianProjectedFit.fitted_projected_indicator_nested (companion paper)
- NonGaussianProjectedFit.fitted_projected_indicator_nested_oracle (companion paper)
- NonGaussianProjectedFit.secondaryMarks_noise (companion paper)
- NonGaussianProjectedFit.leadingMarks_noise (companion paper)
- NonGaussianProjectedFit.fitted_secondary_limit (companion paper)
- NonGaussianProjectedFit.fitted_ks_calibration (companion paper)
- NonGaussianProjectedFit.scale_ratio_mlreml (companion paper)
- NonGaussianProjectedFit.fitted_ks_pvalue_expansion (companion paper)
- NonGaussianProjectedFit.fitted_ks_mc_calibration (companion paper)
- NonGaussianProjectedFit.indicatorCdf_eq_card (companion paper)
- NonGaussianProjectedFit.indicatorCdf_mem (companion paper)
- NonGaussianProjectedFit.canonical_le_index_dist (companion paper)
- NonGaussianProjectedFit.cdfError_bddAbove (companion paper)
- NonGaussianProjectedFit.le_cdfError (companion paper)
- NonGaussianProjectedFit.cdfError_small (companion paper)
- NonGaussianProjectedFit.fitted_cvm_pvalue_uniform (companion paper)
- NonGaussianProjectedFit.mcPValue_gridRSS (companion paper)
- NonGaussianProjectedFit.fitted_cvm_mc_calibration (companion paper)
- NonGaussianProjectedFit.withinDev_effects (companion paper)
- NonGaussianProjectedFit.withinEnergy_comp (companion paper)
- NonGaussianProjectedFit.noise_mul_within (companion paper)
- NonGaussianProjectedFit.noise_energy_split (companion paper)
- NonGaussianProjectedFit.bandMax_bddAbove (companion paper)
- NonGaussianProjectedFit.card_le_bandMax (companion paper)
- NonGaussianProjectedFit.bandMax_nonneg (companion paper)
- NonGaussianProjectedFit.flip_count_of_band (companion paper)
- NonGaussianProjectedFit.fitted_projected_indicator_nested_energy (companion paper)
- NonGaussianProjectedFit.fitted_projected_indicator_nested_energy_oracle (companion paper)
- NonGaussianProjectedFit.fitted_projected_indicator_nested_energy_band (companion paper)

#### NonGaussianProjectedComplete

`thm:non-gaussian-projected`, end to end. Generic-column copies of the fitted theorems for the
fixed design `[ZH, X_W]` (`fitted_projected_indicator_nested_energy_gen`, `fitted_secondary_limit_gen`,
`fitted_ks_pvalue_expansion_gen`, `fitted_ks_mc_calibration_gen`, `fitted_cvm_mc_calibration_gen`);
the design facts `residual_within_cols`, `within_design_shift` (Q⊥X = X·diag(0, I)) and
`within_design_basis` (the orthonormal factor of Π_W with entries O(n^{-1/2}), constructed from
the row and Gram bounds); the composition of the oracle limit with the fitted process,
`nongaussian_projected_fitted_complete` (flip count) and `_band` (sup-norm form), with the
Gaussian-mixture limit and sup|Ŵ − W^R| → 0; and the fixed-B Monte Carlo calibration
`nongaussian_projected_ks_mc_complete` and, on the cdf index with (O3) and the secondary
domination derived from uniform cdf convergence, `nongaussian_projected_cvm_mc_complete`.

- NonGaussianProjectedFit.fitted_projected_indicator_nested_energy_gen (companion paper)
- NonGaussianProjectedFit.fitted_secondary_limit_gen (companion paper)
- NonGaussianProjectedFit.fitted_ks_pvalue_expansion_gen (companion paper)
- NonGaussianProjectedFit.fitted_ks_mc_calibration_gen (companion paper)
- NonGaussianProjectedFit.fitted_cvm_mc_calibration_gen (companion paper)
- NonGaussianProjectedFit.residual_within_cols (companion paper)
- NonGaussianProjectedFit.within_design_shift (companion paper)
- NonGaussianProjectedFit.within_cols_injective (companion paper)
- NonGaussianProjectedFit.within_design_basis (companion paper)
- NonGaussianProjectedFit.nongaussian_projected_fitted_complete (companion paper)
- NonGaussianProjectedFit.nongaussian_projected_fitted_complete_band (companion paper)
- NonGaussianProjectedFit.nongaussian_projected_ks_mc_complete (companion paper)
- NonGaussianProjectedFit.indicatorCdf_sub_le_index_dist (companion paper)
- NonGaussianProjectedFit.nongaussian_projected_cvm_mc_complete (companion paper)

### The results of Section S1.3 on non-Gaussian observation errors (paper2, 23 October 2026)

`thm:ng-intercepts` (projected indicator processes, nested random intercepts) is the theorem
`thm:non-gaussian-projected` of the technical report, restated in the paper's notation; its formal
counterparts are the modules of the section "Projected indicator processes under non-Gaussian
errors" above, restored into this version of the project: part (a)
NonGaussianProjectedOracle.nongaussian_projected_oracle_indicator_limit_within (companion paper),
parts (b)–(c) NonGaussianProjectedFit.nongaussian_projected_fitted_complete (companion paper),
NonGaussianProjectedFit.nongaussian_projected_ks_mc_complete (companion paper) and
NonGaussianProjectedFit.nongaussian_projected_cvm_mc_complete (companion paper), and the ML/REML
sentence NonGaussianProjectedFit.scale_ratio_mlreml (companion paper) (entry 46 of
STATEMENT_CHANGES.md records the differences between the written and the formal statements).

`lem:ng-clt` (weighted central limit theorem and error energy): the first assertion is
NonGaussianCLT.tendstoInDistribution_weighted_sum_div (companion paper) (independent coordinates
with a common centred law, deterministic weights with `∑ a² → 1` and `max |a| → 0`); the energy
assertion is NonGaussianCLT.energy_quadratic_form_lln (companion paper) with
NonGaussianCLT.energy_sum_sq_eq_trace (companion paper) (module `NonGaussianCLTEnergy`). The written lemma assumes a uniform
fourth-moment bound in place of a common law; the formal statements are the common-law versions.

`thm:ng-leverage` (projected smooth processes under vanishing leverage) and `rem:ng-mechanism` are
written arguments without a formal counterpart. The central limit theorem and the fourth-moment
tightness argument of its Step 1 follow the modules `NonGaussianCLT` and `NonGaussianOracleSmooth`;
the Lindeberg replacement of Step 2 is not formalised.

### Exact conditional calibration for arbitrary fixed designs (11 October 2026)

`thm:exact-main` of the Statistical Papers version (the exact rotation calibration of the main text) for an arbitrary fixed design: the reference marks `c_a + d√r Rξ_b/‖Rξ_b‖` built from the fitted summaries make the observed and reference statistic vectors conditionally iid given `(Πy, ‖Ry‖²)`, so the single-column plus-one p-value and the symmetric minimum-p rule are conservative for every `n`, design, random-effect law and `B`, with equality for a single column without ties. `ExactConditionalCalibration.exact_conditional_calibration_general` (any measurable statistic of the summaries and the mark vectors, any fit matrices `A_j` with `A_j R = R`), `ExactConditionalCalibrationFO.exact_conditional_calibration_FO` / `_fitted` (the actual F with any whitener `W` satisfying `W R = R`, and O), `ExactConditionalCalibrationContained` (zero-offset reduction under containment or the orthogonal split, recovering the kernel of `SphericalCalibration`), `ExactConditionalCalibrationSingle` (single-column exactness without ties and the minimum-p tie interval).

#### ExactConditionalCalibration

- `ResidualProcesses.ExactConditionalCalibration.reference_marks_measurable`
- `ResidualProcesses.ExactConditionalCalibration.reference_statistic_measurable`
- `ResidualProcesses.ExactConditionalCalibration.reference_kernel_apply`
- `ResidualProcesses.ExactConditionalCalibration.reference_kernel_eq_diagnostic`
- `ResidualProcesses.ExactConditionalCalibration.actual_statistic_conditional_kernel`
- `ResidualProcesses.ExactConditionalCalibration.exact_conditional_calibration_general`

#### ExactConditionalCalibrationFO

- `ResidualProcesses.ExactConditionalCalibrationFO.fitted_residual_measurable`
- `ResidualProcesses.ExactConditionalCalibrationFO.fitted_O_measurable`
- `ResidualProcesses.ExactConditionalCalibrationFO.whitened_diagnostics_measurable`
- `ResidualProcesses.ExactConditionalCalibrationFO.whitened_diagnostics_preserve`
- `ResidualProcesses.ExactConditionalCalibrationFO.whitening_preserves`
- `ResidualProcesses.ExactConditionalCalibrationFO.whitened_diagnostics_fitted`
- `ResidualProcesses.ExactConditionalCalibrationFO.fitted_diagnostics_preserve`
- `ResidualProcesses.ExactConditionalCalibrationFO.exact_conditional_calibration_FO`
- `ResidualProcesses.ExactConditionalCalibrationFO.exact_conditional_calibration_fitted`

#### ExactConditionalCalibrationContained

- ExactConditionalCalibrationContained.isCondKernel_congr_ae (companion paper)
- ExactConditionalCalibrationContained.summary_noise_vanishes (companion paper)
- ExactConditionalCalibrationContained.zero_offset_reference_marks (companion paper)
- ExactConditionalCalibrationContained.offset_free_reference_marks (companion paper)
- ExactConditionalCalibrationContained.zero_offset_kernel_eq (companion paper)
- ExactConditionalCalibrationContained.zero_offset_reduction (companion paper)
- ExactConditionalCalibrationContained.contained_O_offset (companion paper)
- ExactConditionalCalibrationContained.orthogonal_O_offset (companion paper)
- ExactConditionalCalibrationContained.contained_O_reduction (companion paper)
- ExactConditionalCalibrationContained.orthogonal_O_reduction (companion paper)
- ExactConditionalCalibrationContained.grid_statistics_measurable (companion paper)
- ExactConditionalCalibrationContained.offset_free_kernel_eq_primary (companion paper)
- ExactConditionalCalibrationContained.contained_grid_reduction (companion paper)

#### ExactConditionalCalibrationSingle

- `ResidualProcesses.ExactConditionalCalibrationSingle.single_rejection_pi`
- `ResidualProcesses.ExactConditionalCalibrationSingle.single_rejection_le`
- `ResidualProcesses.ExactConditionalCalibrationSingle.single_rejection_exact`
- `ResidualProcesses.ExactConditionalCalibrationSingle.pvalue_event`
- `ResidualProcesses.ExactConditionalCalibrationSingle.floor_le_succ`
- `ResidualProcesses.ExactConditionalCalibrationSingle.single_pvalue_le`
- `ResidualProcesses.ExactConditionalCalibrationSingle.single_pvalue_exact`
- `ResidualProcesses.ExactConditionalCalibrationSingle.product_rank_pi`
- `ResidualProcesses.ExactConditionalCalibrationSingle.minp_rejection_ge`
- `ResidualProcesses.ExactConditionalCalibrationSingle.minp_pvalue_interval`
- `ResidualProcesses.ExactConditionalCalibrationSingle.exact_conditional_calibration_single`

### Theorem 8 without (R) and (T): the noise-dimension normalisation (11 October 2026)

`thm:projected-main` of the Statistical Papers version, second form (STATEMENT_CHANGES entry 49):
the conclusions of main Theorem 8 hold when the rank condition (R) and the trace condition (T)
are replaced by consistency of the fitted noise variance, `σ̂² →p σ²`, and a diverging noise
dimension `r = n − rank[Z, X] → ∞`, for any fit that is a measurable function of the sufficient
summaries `(Πy, ‖Ry‖²)`; no likelihood, rank, trace or random-effect moment hypothesis enters.
The `n`-normalised radial coupling of `GaussianRadialCoupling`/`RadialKernelLocalisation`/
`ProjectedRadialProcess` uses `rank(Z)/n → 0` through `‖(I−S)z‖²/n → 1`; this module repeats
the coupling with the energy normalised by `r`, where `‖R z‖²` has the chi-square law with `r`
degrees of freedom by the orthonormal coordinate law of `GaussianSubspaces`
(`noise_energy_tail_dim`, Chebyshev bound `normalSquareVariance/(r a²)`). The spherical draw is
unchanged (`radial_draw_dim`: the two normalisations give the same draw), so
`general_scale_calibration_dim`, `summary_fit_general_calibration_dim`,
`contained_O_calibration_consistent` and `orthogonal_O_calibration_consistent` (the orthogonal split
`X = [ZH, X_W]T`, `ZᵀX_W = 0`) are the original assemblies with that one step replaced; the
original theorems are untouched. Written counterpart: the last sentence of main Theorem 8 and the
proof of Theorem 8 in Appendix A, which uses (R) and (T) only through Lemma 6 and `r → ∞`.

#### DimensionRadialCalibration

- `ResidualProcesses.DimensionRadialCalibration.noise_energy_coordinates`
- `ResidualProcesses.DimensionRadialCalibration.noise_energy_tail_dim`
- `ResidualProcesses.DimensionRadialCalibration.noise_energy_converges_dim`
- `ResidualProcesses.DimensionRadialCalibration.radial_factor_converges_dim`
- `ResidualProcesses.DimensionRadialCalibration.factor_ratio_normalisation`
- `ResidualProcesses.DimensionRadialCalibration.radial_draw_dim`
- `ResidualProcesses.DimensionRadialCalibration.uniform_radial_process_bound_dim`
- `ResidualProcesses.DimensionRadialCalibration.conditional_radial_replacement_dim`
- `ResidualProcesses.DimensionRadialCalibration.projected_radial_replacement_dim`
- `ResidualProcesses.DimensionRadialCalibration.general_scale_calibration_dim`
- `ResidualProcesses.DimensionRadialCalibration.summary_fit_general_calibration_dim`
- `ResidualProcesses.DimensionRadialCalibration.contained_O_calibration_consistent`
- `ResidualProcesses.DimensionRadialCalibration.orthogonal_O_calibration_consistent`

### Theorem `thm:power` for the implemented fitted-grid statistic (12 October 2026)

`FittedGridConsistency` extends `Consistency` from the whole-line supremum to the
statistic that is computed, the maximum of the path over the fitted ordering
values (entry 53 of `STATEMENT_CHANGES.md`). The grid is a data-dependent family
of `N m` points of the index set of the paths.

#### FittedGridConsistency

- `ResidualProcesses.FittedGridConsistency.abs_gridValues_le_norm`
- `ResidualProcesses.FittedGridConsistency.norm_gridValues_le`
- `ResidualProcesses.FittedGridConsistency.abs_div_sub_div`
- `ResidualProcesses.FittedGridConsistency.grid_lower_bound`
- `ResidualProcesses.FittedGridConsistency.primary_grid_statistic_diverges`
- `ResidualProcesses.FittedGridConsistency.primary_grid_statistic_diverges_of_attained`
- `ResidualProcesses.FittedGridConsistency.grid_tight_of_path_tight`
- `ResidualProcesses.FittedGridConsistency.statisticPath_norm`
- `ResidualProcesses.FittedGridConsistency.grid_pvalue_tendsto_zero`
- `ResidualProcesses.FittedGridConsistency.grid_mc_pvalue_rejects`
- `ResidualProcesses.FittedGridConsistency.lipschitz_visibility`
- `ResidualProcesses.FittedGridConsistency.grid_consistency_of_secondary`
- `ResidualProcesses.FittedGridConsistency.grid_consistency_projected_smooth`
- `ResidualProcesses.FittedGridConsistency.grid_consistency_whitened_smooth`


## GLS correction under misspecified covariance (19 October 2026)

Theorem `thm:gls-cluster` in `sections/si-gls-robust.tex` is represented by
GLSClusterValidity.regularFit (companion paper),
GLSClusterValidity.ks_valid (companion paper), and
GLSClusterValidity.cvm_valid (companion paper).

The formal `Problem` defines the actual residual primary, sample design
averages, inverse GLS projection and implemented multiplier scores.
`Assumptions` contains iid complete outer groups, finite error second moment,
bounded designs, local deterministic smooth-matrix bounds, centred raw and
derivative moments, a consistent fit with sqrt(G) times squared parameter
error tending to zero, GLS normal equations, measurability and nonsingular
population design. It DOES NOT assume an influence expansion, consistency of
the GLS projection, covariance consistency or estimated-score accuracy.
Those are conclusions. Singular empirical design matrices are allowed on
events whose probabilities vanish, and the limiting score covariance may
be singular provided at least one coordinate has positive variance.

`SmoothMark` records the local Lipschitz and quadratic Taylor inequalities.
`GLSClusterSmoothConditions` derives them from bounded first derivatives and
locally Lipschitz first derivatives; `GLSClusterTaylor` proves the remainder
using the mean-value theorem. The written C2 condition is a familiar
sufficient condition for these bounds. The model-specific verification of
these analytic bounds and the estimator's rate is an explicit application
obligation, not a claim about every ML/REML fit.

`GLSClusterDesignMean` supplies ALL raw and tangent zero moments from full-design
conditional mean zero. The independent-coefficient and finite nested-sum
conditional-mean lemmas in `GLSClusterAlgebra` establish the stated LMM
implication. Scalar ordering mean independence alone is not asserted to
supply the tangent conditions. There is no correct-covariance, Gaussian
sampling or orthogonal-component premise. The result concerns fixed finite
smooth coordinates and independent outer groups, not indicators, growing
grids or global crossed arrays. Exact real mathematics is checked; Julia
execution and optimizer rates are not certified.

The new declarations are:

- GLSClusterAlgebra.sum_corrected_eq_primary (companion paper)
- GLSClusterAlgebra.projected_residual_identity (companion paper)
- GLSClusterAlgebra.primary_oracle_error_identity (companion paper)
- GLSClusterAlgebra.gls_projection (companion paper)
- GLSClusterAlgebra.score_difference (companion paper)
- GLSClusterAlgebra.independent_coefficient_conditional_zero (companion paper)
- GLSClusterAlgebra.design_weighted_conditional_zero (companion paper)
- GLSClusterAlgebra.nested_error_conditional_zero (companion paper)
- GLSClusterAlgebra.design_weighted_moment_zero (companion paper)
- GLSClusterAlgebra.design_matrix_moment_zero (companion paper)
- GLSClusterCalibration.normalized_score (companion paper)
- GLSClusterCalibration.score_properties (companion paper)
- GLSClusterCalibration.regularFit_of_gls_replacements (companion paper)
- GLSClusterDesignMean.all_moments_zero (companion paper)
- GLSClusterDesignMean.rate_of_root_rate (companion paper)
- GLSClusterLocalize.matrixAverage_eq_smul (companion paper)
- GLSClusterLocalize.empirical_projection (companion paper)
- GLSClusterLocalize.nonsingular_with_high_probability (companion paper)
- GLSClusterMarkBounds.residual_mark_bound (companion paper)
- GLSClusterMarkBounds.residual_mark_square_bound (companion paper)
- GLSClusterMarkBounds.raw_marks_l2 (companion paper)
- GLSClusterMarkBounds.weighted_matrix_taylor (companion paper)
- GLSClusterMarkLimits.weighted_memLp (companion paper)
- GLSClusterMarkLimits.error_envelope_integrable (companion paper)
- GLSClusterMarkLimits.parameter_good (companion paper)
- GLSClusterMarkLimits.smooth_normalized_replacement (companion paper)
- GLSClusterMarkLimits.smooth_design_average (companion paper)
- GLSClusterMarkLimits.smooth_raw_marks_l2 (companion paper)
- GLSClusterPrimitive.Sample.average (companion paper)
- GLSClusterPrimitive.Sample.average_bounded (companion paper)
- GLSClusterPrimitive.op_entry_le (companion paper)
- GLSClusterPrimitive.design_product_bound (companion paper)
- GLSClusterPrimitive.derivative_coordinates (companion paper)
- GLSClusterPrimitive.taylor_of_derivatives (companion paper)
- GLSClusterPrimitive.SmoothMark.weighted_taylor (companion paper)
- GLSClusterProjectionLimit.sum_converges (companion paper)
- GLSClusterProjectionLimit.inverse_consistent (companion paper)
- GLSClusterProjectionLimit.projection_consistent (companion paper)
- GLSClusterProjectionLimit.primary_replacement (companion paper)
- GLSClusterProjectionLimit.average_replacement (companion paper)
- GLSClusterRates.small_pi (companion paper)
- GLSClusterRates.inMeasure_of_small (companion paper)
- GLSClusterRates.continuous_transfer (companion paper)
- GLSClusterRates.small_of_local_bound (companion paper)
- GLSClusterRates.iid_average_converges (companion paper)
- GLSClusterRates.iid_normalized_bounded (companion paper)
- GLSClusterRates.centered_taylor_replacement (companion paper)
- GLSClusterRates.empirical_l2_of_envelope (companion paper)
- GLSClusterScores.l2small_add (companion paper)
- GLSClusterScores.l2small_scaled (companion paper)
- GLSClusterScores.l2small_sum (companion paper)
- GLSClusterScores.l2small_coefficient (companion paper)
- GLSClusterScores.corrected_scores_consistent (companion paper)
- GLSClusterSmoothConditions.derivative_lipschitz_of_second (companion paper)
- GLSClusterSmoothConditions.op_norm_le_of_entries (companion paper)
- GLSClusterSmoothConditions.smoothMark_of_derivatives (companion paper)
- GLSClusterSmoothSum.smooth_sum_replacement (companion paper)
- GLSClusterTaylor.quadratic_remainder (companion paper)
- GLSClusterTaylor.normalized_remainder_bound (companion paper)
- GLSClusterValidity.Problem.estimated_eq (companion paper)
- GLSClusterValidity.Assumptions.fitted_maps_measurable (companion paper)
- GLSClusterValidity.Assumptions.primary_measurable (companion paper)
- GLSClusterValidity.Assumptions.estimate_measurable (companion paper)
- GLSClusterValidity.design_limits (companion paper)
- GLSClusterValidity.regularFit (companion paper)
- GLSClusterValidity.ks_valid (companion paper)
- GLSClusterValidity.cvm_valid (companion paper)

### The permutation calibration (paper 1, Section 4 and supplement Section S2; 23 October 2026)

`lem:block-main` and `lem:perm-inv` (block invariance of the BLUP and of the oracle ordering under
within-block permutations): parts (i) and (iii) are OPExact.predictor_comp_mem (companion paper)
(the BLUP matrix of a design whose columns are constant within blocks, `OPExact.BlockConstantDesign`,
applied to a permuted vector equals the BLUP of the vector, via
OPExact.transpose_withinDev_of_blockConstant (companion paper),
OPExact.predictor_withinDev_of_blockConstant (companion paper),
OPExact.predictor_blockMean_of_blockConstant (companion paper) and
OPExact.blockMean_comp_mem (companion paper)) and OPExact.ordering_act (companion paper); the
nested-intercept case of the design hypothesis is OPExact.blockConstant_of_nested (companion paper).
Part (ii) and the identities under (D+) are not formalised; they are not used by the formal proof of
`thm:perm-main`, which permutes the errors themselves.

`thm:perm-main` (exact permutation calibration): OPExact.op_exchangeable (the
vector of the actual statistic and the `B` reference statistics, the definition `OPExact.opVec`, with
OPExact.opVec_zero (companion paper) and OPExact.opVec_succ (companion paper) identifying its
coordinates and OPExact.opVec_eq_refVec (companion paper) identifying it with the vector of
statistics of the permuted samples, is exchangeable) and
OPExact.op_exact_calibration (the symmetric minimum-p rule over the columns of any
measurable statistic has level at most ⌊α(B+1)⌋/(B+1)), for every `B`, sample size, block
configuration, random-effect law and iid error law, for every block-constant design;
OPExact.op_exact_calibration_nested is the nested random-intercept case. The proof
goes through the abstract `ResidualProcesses.OPExchangeability.exchangeable_of_invariant` and
`ResidualProcesses.OPExchangeability.minp_conservative_of_invariant` (a finite group acting
measure-preservingly on the sample space; `B` independent uniform group elements) and the law
invariance NonGaussianProjectedOracle.law_comp_perm (companion paper). Formalised for independent
errors with a common law independent of the random effects; the general condition (E) of the paper
(any error law invariant under the block permutations conditionally on the random effects) is not
formalised. The single-column p-value bound of the paper is the case `J` a singleton.

`lem:zero-drift` (zero drift of block-constant orderings), `lem:perm-block` (linear statistics of
block permutations), `lem:perm-structure` (the conditional structure given the within-block
multisets), `thm:perm-clt` (conditional central limit theorem for the oracle and the permutation
process), `lem:perm-replace` (the fitted ordering and the second projection) and `prop:perm-fitted`
(asymptotic validity of the implemented permutation test): not formalised; the proofs are the
written arguments of Section S2 of the supplement.

## Contribution-focused rewrite, 30 October 2026

`cor:joint-main` is a corollary applying the existing vector-valued conditional calibration and symmetric-rank result to combined process, scale and statistic columns; it makes no strong family-wise error claim. Since 15 November 2026 it is also stated formally as `EP.joint_calibration`, with its no-ties lower bound `EP.joint_lower_bound` and `EP.joint_lower_unconditional` (last section below). Permutation results and their written proofs are now reported in paper 2. Their OPExactCalibration and OPExchangeability modules remain here in the shared archive, with their existing common-law scope.

## Exact-power extension (15 November 2026)

The statements below previously had written proofs only. Their formal counterparts are in
`exactpower/lean/` (eleven modules, namespace `EP`), compiled against a built copy of this project by
`python3 lean/exactpower/check_proofs.py --paper-lean <built project>` (see `exactpower/README.txt`;
record in `../validation/lean-exactpower-20261116-audit.txt`, earlier runs
`../validation/lean-exactpower-20261115-round2.txt` and `../validation/lean-exactpower-20261115.txt`). The differences between the written and the formal
statements are in `STATEMENT_CHANGES.md`, the two entries of 15 November 2026.

| Statement | Label | Formal counterpart (namespace `EP`) |
| --- | --- | --- |
| Lemma S (mean square of the exact secondary statistics) | `lem:exact-secondary-moment` | second-moment matrix `R/r` of the projected direction: `integral_ratio`, `direction_moment`, `projected_moment`; first display: `secondary_point_moment`, `secondary_point_le`; root-mean-square case: `rms_moment_le`; supremum case: `sup_gaussian_moment`, `increment_le`, `polar_moment`, `sup_transfer`, `sup_moment_comparable`, `sup_moment`, `sup_moment_lintegral` (finite threshold sets with an anchor threshold); `sup_moment_finite` (any finite threshold set, anchor adjoined), `sup_moment_seq` (countable threshold sets: reduction to finite ones by monotone, bounded convergence); `path_right_continuous`, `sup_real_eq_sup_rat`, `ks_moment` (whole-line supremum for nonincreasing, left-continuous weights with values in [0,1]; the indicator, every continuous and the quintic weight: `indicator_left_continuous`, `indicator_antitone`, `indicator_bounds`, `weight_left_continuous`, `quintic_left_continuous`); with the cited theorems `SudakovFerniqueBM`, `SudakovFerniqueFinite` (Sudakov-Fernique inequality with the Brownian comparison process and E max B = sqrt(2/pi), for one and for every finite index set) and `GaussianPoincare` (Gaussian Poincare inequality for Lipschitz functions) as hypotheses |
| Theorem S (power bound for the exact tests) | `thm:exact-power` | (i) `gap_le_of_reach`, `single_reach_le`, `reach_union_le`, `exact_power_i`; (ii) `radius_sq_le`, `profiled_variance_ge`, `rate_le`, `exact_power_ii`; (iii) `eq_of_rank_le_one`, `minp_rank_le`, `minp_pvalue_le`, `exact_power_iii` |
| Corollary S (consistency of the exact tests) | `cor:exact-consistency` | `consistency_of_bound`, `unconditional_bound`; (a) `exact_consistency_ks` (KS statistic, through `ResidualProcesses.Consistency.primary_statistic_diverges`), `exact_consistency_grid` (grid statistic `K_n` at a finite scale under (P1-G), through `ResidualProcesses.FittedGridConsistency.primary_grid_statistic_diverges`); (b) `exact_consistency_rootCvm`; (c) `consistency_of_bound` with the offset condition as hypothesis |
| Main Theorem 8 | `thm:consistency-main` | for the actual exact draws: `ksSeminorm`, `power_bound_ks` (whole-line KS statistic), `finiteSeminorm`, `power_bound_finite` (supremum over any finite threshold set, including the grid statistic `K_n`), `supSeminorm`, `power_bound_sup` (finite linearly ordered threshold set with an anchor), all with the two cited hypotheses; `sqrt_integral_add_le`, `rmsSeminorm`, `power_bound_rms` (root-mean-square statistic); these compose `exact_power_ii` with the moment bounds above (`power_bound_of_moment`); the consequence under `r tau^2 -> infinity` in probability is `consistency_of_rate`, the case `r -> infinity` and `tau >= delta` is `consistency_of_bound`; the minimum-`p` sentence is `exact_power_iii`, for the actual draws `power_bound_minp` (with `pvalue_gt_of_reach`) |
| Root-CvM variant of Theorem S-power | `thm:power` | `rootCvm_le_ks`, `rootCvm_sub_le`, `rootCvm_primary_diverges`, `pvalue_of_diverge`, `rootCvm_consistency` (conditional `p`-value), `rootCvm_mc_rejects` (Monte Carlo `p`-value with fixed `B`) |
| Corollary 5 (joint calibration) | `cor:joint-main` | `jointStat`, `jointStat_measurable`, `joint_calibration`; lower bound under the no-ties condition: `iid_minp_lower`, `joint_lower_bound` (conditional on the summaries), `joint_lower_unconditional` |
| Numerical example after Proposition 3 (`B = 999`, five scales, level 0.05) | `prop:finite-rank-main` | `minp_example_B999` |
| Remark after Theorem S (exact second moment of a root-mean-square statistic) | `thm:exact-power` | `rms_moment_eq`, `power_bound_rms_exact` |
| Theorem 8 for ML and REML fits (`σ̂² ≥ ‖R y‖²/n`) | `thm:consistency-main` | `profiled_sigma_ge` (from `profiled_variance_ge`) |
| Discussion of (P1-G) (Section S-conditions): the quintic weight and the sufficient condition | `thm:power`, `cor:exact-consistency` | `baseFirst_abs_le`, `quintic_hasDerivAt`, `quintic_deriv_formula`, `quintic_lipschitz`, `quintic_visibility`, `tendsto_mul_of_bounded`, `p1g_of_quintic`, `visibility_sub_le`, `p1g_transfer_of`, `p1g_transfer` |
| Conditional moments and their scope (Section S-detection): mean independence through lower half-lines, unconditionally and conditionally on the design | — | `setIntegral_preimage_zero`, `mean_independence_iff`, `rectangles`, `rectangles_isPiSystem`, `rectangles_generate`, `mean_independence_cond_iff` |
| The form of conditional tightness (after the proof of Theorem S-power): the `Exp(1)` example | `thm:power` | `gaussian_Icc_le`, `gaussian_tail_gt`, `exp_score_not_tight` |

The historical abstract comparison assumes the Sudakov–Fernique and Gaussian Poincaré
inequalities. The current Theorem 8 uses the direct prefix-reflection proof in `EPOrderedKS`.

Audit of assumed hypotheses (16 November 2026). Every hypothesis of the theorems named in this
section and of the base theorems of the statement map for the main text (294 occurrences in 59
theorems) was classified and checked; the details are in the section "Audit of assumed hypotheses
(16 November 2026)" of `exactpower/README.txt`. The three named cited hypotheses are faithful to
their sources (the Sudakov-Fernique inequality with `E sup_[0,1] B = sqrt(2/pi)`, and the Gaussian
Poincare inequality extended to Lipschitz functions) and hold on `R^1`
(`Audit.sudakovFerniqueBM_fin1`, `Audit.sudakovFerniqueFinite_fin1`, `Audit.gaussianPoincare_fin1`,
module `EPAudit`); the hypothesis bundles of `power_bound_ks`, `power_bound_finite`,
`power_bound_sup`, `power_bound_rms`, `exact_consistency_ks`, `joint_calibration`,
`minp_example_B999` and of the base theorems `exact_conditional_calibration_general`,
`exact_conditional_calibration_fitted`, `exact_conditional_calibration_single`,
`minp_pvalue_interval` and `general_conditional_representation` are satisfied in Lean in a
one-observation instance (`Audit.power_bound_ks_hypotheses` and the other `*_hypotheses`
theorems, `Audit.no_ties_gaussian`, `Audit.gaussian_columns_atomless`), the others by the written
instances listed there. No hypothesis is unfaithful or unsatisfiable, nothing was repaired, and no
statement in the table above changes its status.

### Exact KS on a finite grid (20 November 2026)

For `lem:exact-secondary-moment` and `thm:consistency-main`, `EP.grid_trace_moment` bounds the integral of the squared maximum of the actual spherical draw by the sum of the exact projected second moments. `EP.grid_ks_power_moment` supplies the constant 2 whenever the normalized projected trace is at most 2. For every instance of the paper’s common ordering, `EP.OrderedKS.whole_line`, `EP.OrderedKS.grid_moment`, `EP.OrderedKS.power_whole_line` and `EP.OrderedKS.power_grid` give the constant 2, independent of the design and of the two comparison inequalities. The Gaussian prefix and projection steps are `EP.GaussianPrefix.prefix_moment` and `EP.ProjectionMaximum.contract`.

### Assembled statements (27 November 2026)

Thirteen new modules in `exactpower/lean/`; no existing module changed. They state and prove, for every
numbered statement of the paper and of the supplement, the printed conclusion under the printed
hypotheses, from the theorems that until then were combined in the written proofs. The table "Current
manuscript (27 November 2026)" at the top of this file lists the theorems by statement.

- `EPActual` (namespace `EP.Actual`): the consistency statements of `EPPower` and `EPKolmogorov`
  take an abstract conditional rejection probability `prej` that satisfies the power bound. `EP.Actual`
  instantiates it with the rejection probability of the exact test itself (the probability, over `B`
  independent standard Gaussian vectors, that the Monte Carlo `p`-value computed from the rotations
  exceeds `1/(B+1)`); the power bounds discharge the hypothesis `hbound`. Designs, ordering values,
  response, error-variance estimate and offset may depend on the sample and on the outcome.
- `EPRateML`: the power bounds and the theorems of `EPActual` for ML and REML fits, with the profiled
  error variance (divisor `n` or `n − p`) in place of the hypothesis `σ̂² ≥ ‖R y‖²/n`.
- `EPRateJoint`, `EPRateColumns`: the unconditional forms `Pr(p̂ ≤ α) → 1` and
  `Pr{p̂ > 1/(B+1)} ≤ B C_T/(r δ²) + o(1)` under the product of the law of the data and the law of the
  Gaussian vectors, for the KS, grid and root-mean-square statistics and for the minimum-`p` rule with
  any of the three as detecting column. The measurability of the rejection event is a hypothesis.
- `EPRateMoment`: Lemma S3 as one theorem, with the constant 2 for the supremum over any set of
  thresholds (from `OrderedKS.whole_line` by monotonicity). `EPRatePower`: Theorem S4 (i) and (iii) for
  the actual rotations. No theorem of these modules assumes a result of the literature.
- `EPRateGaussian`: Theorem S5 for Gaussian draws, with the Monte Carlo conclusion, the grid statistic
  with indicator weights (no (P1-G)) and (P0) in its printed operator-norm form.
- `EPExactLaw`: Proposition 2. `EPExactInstances`: Theorem 4 and Corollaries 5 and 6 for the marks
  `R y`, `R = I − [X, Z][X, Z]⁺` (the identity `A R = R` is derived from the Lemma 1 theorems;
  Corollary 6 uses the design `[Z, X]`). `EPExactSecondary`: Proposition S1 for a general whitener.
  `EPExactMean`, `EPHomogeneous`: Proposition 7 and Proposition S7, including part (b), the sign of
  `κ`, degenerate ordering values and the finite-scale case of part (c). `EPExactAnchored`: Lemma S10
  for a general process with sub-Gaussian increments.
- Check: `python3 lean/exactpower/check_proofs.py`, 30 modules, 361 named declarations, axioms
  `propext`, `Classical.choice`, `Quot.sound` only (`../validation/lean-exactpower-20261127.txt`).

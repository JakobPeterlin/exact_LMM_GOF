# Main-text statement map (Statistical Papers version, restructured: R marks)

Every numbered statement of `main.pdf`, its counterpart(s) in the Supplementary Information
(labels with their S-numbers) and the Lean modules that verify it; the module-level theorem
lists and the recorded differences are in `lean/PROOF_MAP.md` and `lean/STATEMENT_CHANGES.md`.

| Main text | Label | Supplement | Lean |
|---|---|---|---|
| Lemma 1 | `lem:residual-space` |  | GLSProjections.combined_covariance, GLSProjections.inverse_fixes_combined, DiagnosticDecomposition.sqrt_fixes_combined, DiagnosticDecomposition.whitening_fixes_combined, GLSProjections.estimator_annihilates_combined, GLSProjections.residual_fixes_combined, GLSProjections.predictor_annihilates_combined, GeneralProjection.residual_matrix_annihilates, ProjectedLikelihood.residual_quadratic_decomposition, LikelihoodSummaries.profiled_quadratic_summary, LikelihoodSummaries.ml_objective_summary, LikelihoodSummaries.reml_objective_summary |
| Proposition 2 | `prop:exact-main` | prop:exact-F (S1) | EP.ExactLaw.exact_main_prop, EP.ExactLaw.exact_main_prop_fit, EP.ExactLaw.symmetric_root_admissible |
| Proposition 3 | `prop:finite-rank-main` |  | WeakRankCalibration.minp_exchangeable; the numerical example after it: EP.minp_example_B999 |
| Theorem 4 | `thm:exact-main` |  | EP.ExactInstances.exact_main_single, EP.ExactInstances.exact_main_minp |
| Corollary 5 | `cor:joint-main` |  | EP.ExactInstances.joint_main |
| Corollary 6 | `cor:blind-main` |  | EP.ExactInstances.blind_main, EP.ExactInstances.blind_main_single |
| Proposition 7 | `prop:mean-main` | prop:mean-function (S7) | EP.ExactMean.prop_mean_main |
| Theorem 8 | `thm:consistency-main` | thm:exact-power (S4); cor:exact-consistency (S6) | bound: EP.RateML.power_whole_line_ml, EP.RateML.power_grid_ml, EP.RateML.power_bound_rms_ml; consistency: EP.RateJoint.ks_joint, EP.RateJoint.grid_joint, EP.RateJoint.rms_joint; minimum-p rule: EP.RateML.power_bound_minp_ml, EP.RateColumns.minp_ks_joint, EP.RateColumns.minp_grid_joint, EP.RateColumns.minp_rms_joint |

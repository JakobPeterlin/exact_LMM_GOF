import EPExactInstances
import ResidualProcesses.GeneralWhitenerGram
import ResidualProcesses.SphericalDiagnosticDraw

/-! **Proposition `prop:exact-main`** (exact conditional law of the primary
processes), in one place, for the paper's marks: the projected marks
`σ̂⁻¹ R M̂ y` (`R = I − [X, Z][X, Z]⁺`) and the `F` marks `σ̂⁻¹ A M̂ y` for an
`H`-measurable whitener `A` with `A V̂ Aᵀ = I` and `A R = R`.

* `exact_main_prop_fit`: the ML and REML objectives, the GLS coefficients and the
  fitted orderings depend on `y` only through the summaries `(Πy, ‖Ry‖²)`
  (from `LikelihoodSummaries`).
* `exact_main_prop`: the conditional law given the summaries of the joint mark
  vector is the kernel `diagnosticKernel` (`actual_diagnostic_conditional_kernel`),
  and at the observed summaries that kernel is the law of
  `(c_a + ‖z₀‖ Rξ/‖Rξ‖)_a` with `ξ ~ N(0, I)`, `c_a = 0` for the projected marks
  and `c_F = σ̂⁻¹ A M̂ Π y` (`diagnostic_kernel_gaussian`); the projected marks are
  `z₀ = σ̂⁻¹ R y`; `c_F = ê^F − z₀` (`primary_decomposition`), `c_F ∈ ran(Π)`
  (from `GeneralWhitenerGram.whitener_transpose_fixes`) and `c_F` is a measurable
  function of the summaries.
* `symmetric_root_admissible`: the symmetric root `V̂^{-1/2}` satisfies both
  conditions on `A`. -/

open MeasureTheory ProbabilityTheory Matrix

namespace EP
namespace ExactLaw

open ResidualProcesses ProjectedLikelihood LikelihoodSummaries GaussianSubspaces RandomLMMKernels
  GLSProjections LMMOracle LMMWhitening GeneralConditionalMarks SphericalDiagnosticDraw
  DiagnosticDecomposition ExactInstances MatrixMeasurability

variable {Ω ι κ p : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

omit [DecidableEq ι] in
theorem norm_toLp_eq_sqrt (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (PredictionMatrices.sqNorm v) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  rfl

/-- `R Π = 0`. -/
theorem noise_mul_mean (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    noiseProjection Z X * meanProjection Z X = 0 := by
  rw [meanProjection, Matrix.mul_sub, Matrix.mul_one]
  exact sub_eq_zero.mpr (GeneralProjection.residual_matrix_idempotent _).symm

/-- `R A = R` for a whitener with `A V̂ Aᵀ = I` and `A R = R` (transpose of
`GeneralWhitenerGram.whitener_transpose_fixes`). -/
theorem noise_mul_whitener (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (hG : G.PosSemidef) (A : Matrix ι ι ℝ)
    (hAV : A * relativeCovariance Z G * A.transpose = 1)
    (hAR : A * noiseProjection Z X = noiseProjection Z X) :
    noiseProjection Z X * A = noiseProjection Z X := by
  have h := congrArg Matrix.transpose
    (GeneralWhitenerGram.whitener_transpose_fixes Z X G hG A hAV hAR)
  have hRt : (noiseProjection Z X).transpose = noiseProjection Z X :=
    GeneralProjection.residual_matrix_symmetric _
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hRt] using h

/-- **Proposition `prop:exact-main`, first sentence**: for every feasible
covariance `t I + Z G Zᵀ` (`G ⪰ 0`, `t > 0`) the ML objective, the REML
objective (contrast basis of `col(X)^⊥`, full-rank `X`), the GLS coefficients
and every fitted ordering `X Γ̂ y + Ĥ_S y` take the same value at two responses
with the same summaries `(Πy, ‖Ry‖²)`.  Combines `ml_objective_summary`,
`reml_objective_summary`, `gls_uses_summary` and `partial_ordering_uses_summary`. -/
theorem exact_main_prop_fit (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (y y' : ι → ℝ)
    (hyy : summary Z X y = summary Z X y') (G : Matrix κ κ ℝ) (t : ℝ)
    (hG : G.PosSemidef) (ht : 0 < t) :
    profiledObjective X (covariance Z G t) y = profiledObjective X (covariance Z G t) y' ∧
    (Function.Injective X.mulVec →
      REMLProjected.contrastObjective (ContrastBasis.contrastMatrix X) (covariance Z G t) y =
        REMLProjected.contrastObjective (ContrastBasis.contrastMatrix X) (covariance Z G t) y') ∧
    GLSProjections.estimator X (covariance Z G t) *ᵥ y =
      GLSProjections.estimator X (covariance Z G t) *ᵥ y' ∧
    ∀ H : Matrix κ κ ℝ,
      partialOrderingMatrix Z X G H t *ᵥ y = partialOrderingMatrix Z X G H t *ᵥ y' := by
  refine ⟨?_, fun hX ↦ ?_, ?_, fun H ↦ ?_⟩
  · rw [ml_objective_summary Z X G t hG ht y, ml_objective_summary Z X G t hG ht y', hyy]
  · rw [reml_objective_summary Z X _ G t hX hG ht (ContrastBasis.contrast_matrix_orthonormal X)
      (ContrastBasis.contrast_matrix_spans X) y,
      reml_objective_summary Z X _ G t hX hG ht (ContrastBasis.contrast_matrix_orthonormal X)
      (ContrastBasis.contrast_matrix_spans X) y', hyy]
  · rw [gls_uses_summary Z X G t hG ht y, gls_uses_summary Z X G t hG ht y', hyy]
  · rw [partial_ordering_uses_summary Z X G H t hG ht y,
      partial_ordering_uses_summary Z X G H t hG ht y', hyy]

/-- **Proposition `prop:exact-main`** (exact conditional law of the primary
processes).  Model `y = Xβ + Zb + σε`, `ε ~ N(0, I)` independent of `b` (any
law); a feasible fit `q ↦ (σ̂ > 0, Ĝ ⪰ 0)` and a whitener `q ↦ A` that are
measurable functions of the summaries `q = (Πy, ‖Ry‖²)`, with `A V̂ Aᵀ = I` and
`A R = R`.  Marks: `false ↦ σ̂⁻¹ R M̂ y` (every projected process), `true ↦
σ̂⁻¹ A M̂ y` (`F`).  Conclusions:
1. given the summaries, the mark vector has the conditional law `K`;
2. at the summaries of any response `u`, `K` is the law of
   `(c_a + ‖z₀‖ Rξ/‖Rξ‖)_a`, `ξ ~ N(0, I)`, with `c_false = 0`,
   `c_true = c_F = σ̂⁻¹ A M̂ Π u` and `z₀ = σ̂⁻¹ R u`;
3. the projected marks equal `z₀`;
4. `c_F = ê^F − z₀`;
5. `c_F ∈ ran(Π)`;
6. `c_F` is a measurable function of the summaries.
Combines `actual_diagnostic_conditional_kernel`, `diagnostic_kernel_gaussian`,
`primary_decomposition`, `GLSProjections.residual_fixes_combined` (through
`markMap_fixes`), `projected_marks_eq` and
`GeneralWhitenerGram.whitener_transpose_fixes`. -/
theorem exact_main_prop (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale) (hs0 : ∀ q, 0 < scale q)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (hmW : Measurable W)
    (hWV : ∀ q, W q * relativeCovariance Z (G q) * (W q).transpose = 1)
    (hW : ∀ q, W q * noiseProjection Z X = noiseProjection Z X) :
    let y := fun ω ↦ X *ᵥ β + Z *ᵥ b ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let K := diagnosticKernel Z X scale hs (markMap Z X W G) (markMap_measurable Z X W G hmW hmG)
    let z0 := fun u : ι → ℝ ↦ (scale (summary Z X u))⁻¹ • (noiseProjection Z X *ᵥ u)
    let eF := fun u : ι → ℝ ↦
      (scale (summary Z X u))⁻¹ • (markMap Z X W G (summary Z X u) true *ᵥ u)
    let cF := fun q : (ι → ℝ) × ℝ ↦
      (scale q)⁻¹ • ((W q * residual X (relativeCovariance Z (G q))) *ᵥ q.1)
    (P.map (fun ω ↦ (Q ω, fun j ↦ (scale (Q ω))⁻¹ • (markMap Z X W G (Q ω) j *ᵥ y ω)))).IsCondKernel
      K ∧
    (∀ u, K (summary Z X u) = (standardNormalLaw ι).map (fun ξ ↦ fun j ↦
      (if j then cF (summary Z X u) else 0) +
        ‖WithLp.toLp 2 (z0 u)‖ • (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖⁻¹ •
          (noiseProjection Z X *ᵥ ξ)))) ∧
    (∀ u, (scale (summary Z X u))⁻¹ • (markMap Z X W G (summary Z X u) false *ᵥ u) = z0 u) ∧
    (∀ u, cF (summary Z X u) = eF u - z0 u) ∧
    (∀ u, meanProjection Z X *ᵥ cF (summary Z X u) = cF (summary Z X u)) ∧
    Measurable cF := by
  intro y Q K z0 eF cF
  have hfix := markMap_fixes Z X W G hG hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact actual_diagnostic_conditional_kernel P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs
      (markMap Z X W G) (markMap_measurable Z X W G hmW hmG) hfix
  · intro u
    have : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0, hR⟩⟩
    have hn : ‖WithLp.toLp 2 (z0 u)‖ =
        Real.sqrt (summary Z X u).2 / scale (summary Z X u) := by
      show ‖WithLp.toLp 2 ((scale (summary Z X u))⁻¹ • (noiseProjection Z X *ᵥ u))‖ = _
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs0 _).le),
        norm_toLp_eq_sqrt]
      show _ = Real.sqrt (PredictionMatrices.sqNorm (noiseProjection Z X *ᵥ u)) / _
      rw [div_eq_inv_mul]
    show diagnosticKernel Z X scale hs (markMap Z X W G) (markMap_measurable Z X W G hmW hmG)
      (summary Z X u) = _
    rw [diagnostic_kernel_gaussian]
    congr 1
    funext ξ j
    have hoff : (scale (summary Z X u))⁻¹ •
        (markMap Z X W G (summary Z X u) j *ᵥ (summary Z X u).1) =
        if j then cF (summary Z X u) else 0 := by
      cases j
      · show (scale (summary Z X u))⁻¹ • ((noiseProjection Z X *
          residual X (relativeCovariance Z (G (summary Z X u)))) *ᵥ (meanProjection Z X *ᵥ u)) = 0
        rw [projected_marks_eq, Matrix.mulVec_mulVec, noise_mul_mean, Matrix.zero_mulVec, smul_zero]
      · rfl
    rw [hoff, hn, smul_smul]
    congr 2
    ring
  · intro u
    show (scale (summary Z X u))⁻¹ • ((noiseProjection Z X *
      residual X (relativeCovariance Z (G (summary Z X u)))) *ᵥ u) = _
    rw [projected_marks_eq]
  · intro u
    have h := primary_decomposition Z X (markMap Z X W G (summary Z X u) true)
      (hfix _ true) (scale (summary Z X u)) u
    exact eq_sub_of_add_eq h.symm
  · intro u
    have hRW := noise_mul_whitener Z X (G (summary Z X u)) (hG _) (W _) (hWV _) (hW _)
    have hRc : noiseProjection Z X *ᵥ cF (summary Z X u) = 0 := by
      show noiseProjection Z X *ᵥ ((scale (summary Z X u))⁻¹ •
        ((W (summary Z X u) * residual X (relativeCovariance Z (G (summary Z X u)))) *ᵥ
          (meanProjection Z X *ᵥ u))) = 0
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        hRW, projected_marks_eq, noise_mul_mean, Matrix.zero_mulVec, smul_zero]
    rw [meanProjection, Matrix.sub_mulVec, Matrix.one_mulVec, hRc, sub_zero]
  · exact hs.inv.smul (measurable_mulVec _ _ (measurable_matrix_mul _ _ hmW
      (ExactConditionalCalibrationFO.fitted_residual_measurable Z X G hmG)) measurable_fst)

/-- **Proposition `prop:exact-main`, last sentence**: the symmetric root
`V̂^{-1/2}` (`LMMWhitening.whitening`) satisfies `A V̂ Aᵀ = I` and `A R = R`
(`whitening_covariance`, `whitening_fixes_combined`). -/
theorem symmetric_root_admissible (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    whitening Z G * relativeCovariance Z G * (whitening Z G).transpose = 1 ∧
    whitening Z G * noiseProjection Z X = noiseProjection Z X :=
  ⟨whitening_covariance Z G hG, whitening_fixes_combined Z X G hG⟩

end ExactLaw
end EP

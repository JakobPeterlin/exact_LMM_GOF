import ResidualProcesses.ExactConditionalCalibration

/-! The exact conditional calibration for the actual F and O diagnostics of a
Gaussian ML/REML fit (or any summary-measurable fit `q ↦ (σ̂, Ĝ)` with
`Ĝ ⪰ 0`), with the F process whitened by an arbitrary structured whitener `W`.

`A_F = W (I − XΓ)` and `A_O = P (I − XΓ)` with `P = I − ZZ⁺`,
`Γ = (XᵀV̂⁻¹X)⁻¹XᵀV̂⁻¹`, `V̂ = I + ZĜZᵀ`. The only property of `W` that the
calibration uses is `W R = R` (the supplement's structured whitener satisfies
`W V̂ Wᵀ = I` and `W R = R W = R`; the normalisation `W V̂ Wᵀ = I` plays no
role here). The actual fitted whitener `V̂^{-1/2}` is admissible. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false

namespace ResidualProcesses
namespace ExactConditionalCalibrationFO

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces ProjectedConditional
  GeneralConditionalMarks ConditionalParameterMaps RandomLMMKernels VectorReferenceKernel
  DiagnosticDecomposition ExactConditionalCalibration GLSProjections LMMOracle LMMWhitening
  MatrixMeasurability

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- F with a structured whitener `W q` and O with the projection `P = I − ZZ⁺`:
`true ↦ W q (I − XΓ_q)`, `false ↦ P (I − XΓ_q)`. -/
noncomputable def whitenedDiagnostics (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ)
    (q : (ι → ℝ) × ℝ) (j : Bool) : Matrix ι ι ℝ :=
  if j then W q*residual X (relativeCovariance Z (G q)) else diagnosticO Z X (G q)

omit [DecidableEq κ] in
theorem fitted_residual_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : Measurable G) :
    Measurable (fun q ↦ residual X (relativeCovariance Z (G q))) := by
  have hv := RandomLMMOracle.relative_covariance_measurable (fun _ : (ι → ℝ) × ℝ ↦ Z)
    G measurable_const hG
  have hvi := inverse_measurable.comp hv
  have hinfo : Measurable (fun q ↦ information X (relativeCovariance Z (G q))) :=
    measurable_matrix_mul _ _ (measurable_matrix_mul _ _ measurable_const hvi) measurable_const
  have hl : Measurable (fun q ↦ estimator X (relativeCovariance Z (G q))) :=
    measurable_matrix_mul _ _ (measurable_matrix_mul _ _
      (inverse_measurable.comp hinfo) measurable_const) hvi
  exact matrix_sub_measurable _ _ measurable_const (measurable_matrix_mul _ _ measurable_const hl)

theorem fitted_O_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : Measurable G) :
    Measurable (fun q ↦ diagnosticO Z X (G q)) :=
  measurable_matrix_mul _ _ measurable_const (fitted_residual_measurable Z X G hG)

theorem whitened_diagnostics_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ)
    (hW : Measurable W) (hG : Measurable G) :
    Measurable (whitenedDiagnostics Z X W G) := by
  have hm := fitted_residual_measurable Z X G hG
  apply Measurable.of_eval
  intro j
  cases j
  · exact fitted_O_measurable Z X G hG
  · exact measurable_matrix_mul _ _ hW hm

/-- Both diagnostics fix the pure-error space whenever the whitener does;
`W V̂ Wᵀ = I` is not needed for calibration. -/
theorem whitened_diagnostics_preserve (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ)
    (hG : ∀ q, (G q).PosSemidef)
    (hW : ∀ q, W q*noiseProjection Z X=noiseProjection Z X) :
    ∀ q j, whitenedDiagnostics Z X W G q j*noiseProjection Z X=noiseProjection Z X := by
  intro q j
  have hMR : residual X (relativeCovariance Z (G q))*noiseProjection Z X=noiseProjection Z X :=
    residual_fixes_combined Z X (G q) (hG q)
  cases j
  · exact (diagnostics_preserve_combined Z X (G q) (hG q)).2.2.1
  · show W q*residual X (relativeCovariance Z (G q))*noiseProjection Z X=noiseProjection Z X
    rw [Matrix.mul_assoc,hMR,hW q]

/-- The actual fitted whitener `V̂^{-1/2}` is an admissible structured whitener. -/
theorem whitening_preserves (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : ∀ q, (G q).PosSemidef) :
    ∀ q, whitening Z (G q)*noiseProjection Z X=noiseProjection Z X :=
  fun q ↦ whitening_fixes_combined Z X (G q) (hG q)

/-- With `W = V̂^{-1/2}` the whitened diagnostics are the actual fitted F and O
matrices of `ConditionalDiagnosticAssembly`. -/
theorem whitened_diagnostics_fitted (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) :
    whitenedDiagnostics Z X (fun q ↦ whitening Z (G q)) G=fittedDiagnostics Z X G := by
  funext q j
  cases j <;> rfl

theorem fitted_diagnostics_preserve (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : ∀ q, (G q).PosSemidef) :
    ∀ q j, fittedDiagnostics Z X G q j*noiseProjection Z X=noiseProjection Z X := by
  intro q j
  obtain ⟨hF,_,hO,_⟩ := diagnostics_preserve_combined Z X (G q) (hG q)
  cases j
  · exact hO
  · exact hF

variable {Ω J : Type*} [MeasurableSpace Ω]

/-- Exact conditional calibration of the F process (any structured whitener
`W` with `W R = R`) and the O process, jointly, for an arbitrary fixed design:
the statistic vector may combine both diagnostics across its `J` columns
(for instance `J = Bool × C`: both processes over `C` smoothing scales). The
conclusions are those of `exact_conditional_calibration_general`. -/
theorem exact_conditional_calibration_FO [Fintype J] [Nonempty J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (hmW : Measurable W)
    (hW : ∀ q, W q*noiseProjection Z X=noiseProjection Z X)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (T : ((ι → ℝ) × ℝ) × (Bool → ι → ℝ) → J → ℝ) (hT : Measurable T) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ T (Q ω,fun j ↦ (scale (Q ω))⁻¹ • (whitenedDiagnostics Z X W G (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω,S ω))
    let K := referenceKernel Z X scale hs (whitenedDiagnostics Z X W G)
      (whitened_diagnostics_measurable Z X W G hmW hmG) T hT
    M.IsCondKernel K ∧
    (∀ q, K q=(standardNormalLaw ι).map
      (fun ξ ↦ T (q,referenceMarks Z X scale (whitenedDiagnostics Z X W G) q ξ))) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B (T (q,referenceMarks Z X scale (whitenedDiagnostics Z X W G) q ξ.1),
          fun b ↦ T (q,referenceMarks Z X scale (whitenedDiagnostics Z X W G) q (ξ.2 b))) ≤ α} ≤
            (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 →
      ((M ⊗ₘ (rows K B).prodMkRight (J → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (J → ℝ)) × (Fin B → J → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × ((J → ℝ) × (Fin B → J → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) :=
  exact_conditional_calibration_general P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs
    (whitenedDiagnostics Z X W G) (whitened_diagnostics_measurable Z X W G hmW hmG)
    (whitened_diagnostics_preserve Z X W G hG hW) T hT

/-- The same for the actual fitted matrices `A_F = V̂^{-1/2}(I − XΓ)` and
`A_O = P(I − XΓ)` of the Gaussian ML/REML fit (`fittedDiagnostics`, with
`true ↦ F` and `false ↦ O`). -/
theorem exact_conditional_calibration_fitted [Fintype J] [Nonempty J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (T : ((ι → ℝ) × ℝ) × (Bool → ι → ℝ) → J → ℝ) (hT : Measurable T) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ T (Q ω,fun j ↦ (scale (Q ω))⁻¹ • (fittedDiagnostics Z X G (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω,S ω))
    let K := referenceKernel Z X scale hs (fittedDiagnostics Z X G)
      (fitted_diagnostics_measurable Z X G hmG) T hT
    M.IsCondKernel K ∧
    (∀ q, K q=(standardNormalLaw ι).map
      (fun ξ ↦ T (q,referenceMarks Z X scale (fittedDiagnostics Z X G) q ξ))) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B (T (q,referenceMarks Z X scale (fittedDiagnostics Z X G) q ξ.1),
          fun b ↦ T (q,referenceMarks Z X scale (fittedDiagnostics Z X G) q (ξ.2 b))) ≤ α} ≤
            (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 →
      ((M ⊗ₘ (rows K B).prodMkRight (J → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (J → ℝ)) × (Fin B → J → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × ((J → ℝ) × (Fin B → J → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) :=
  exact_conditional_calibration_general P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs
    (fittedDiagnostics Z X G) (fitted_diagnostics_measurable Z X G hmG)
    (fitted_diagnostics_preserve Z X G hG) T hT

end ExactConditionalCalibrationFO
end ResidualProcesses

import ResidualProcesses.GeneralWhitenerGram
import ResidualProcesses.SecondaryDiagnosticLaw
import ResidualProcesses.ExactConditionalCalibrationFO

/-! **Proposition `prop:exact-F`(b)** (sections/si-exact.tex) for a general
whitener `A` with `A V̂ Aᵀ = I` and `A R = R`, both measurable functions of the
summaries `q = (Πy, ‖Ry‖²)`.

With `J_F = A M̂ V̂^{1/2}` (`GeneralWhitenerGram.whitenedSecondary`),
`E_F = J_F − R` and `Σ_F = I − A X I_X⁻¹ Xᵀ Aᵀ` (`1 − whitenedDesignProjector`):
`E_F R = 0`; the Gaussian secondary marks `J_F ξ_b` (a fresh standard Gaussian
`ξ_b`, independent of the data) have, conditionally on the summaries, the law of
`R ξ + E_F ζ` with `ξ, ζ` independent standard Gaussian; their covariance is
`J_F J_Fᵀ = Σ_F`; `Σ_F` is an orthogonal projection (symmetric, idempotent) equal
to the identity on `ran(R)` (`Σ_F R = R`); `E_F E_Fᵀ = Σ_F − R` and
`0 ⪯ Σ_F − R ⪯ I − R`.

Combines `SecondaryDiagnosticLaw.actual_secondary_conditional_kernel`,
`SecondaryDiagnosticLaw.secondary_kernel_split`,
`SecondaryDiagnosticLaw.extra_annihilates_noise` and
`GeneralWhitenerGram.general_whitener_secondary` (which supplies `J_F R = R`, the
hypothesis of the two `SecondaryDiagnosticLaw` theorems). -/

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace EP
namespace ExactSecondary

open ResidualProcesses ProjectedLikelihood LikelihoodSummaries RandomLMMKernels
  GLSProjections LMMOracle GeneralWhitenerGram SecondaryDiagnosticLaw MatrixMeasurability

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

omit [DecidableEq κ] in
/-- The fitted secondary matrix `q ↦ J_F(q)` of a measurable fit and whitener is
measurable (one diagnostic, index `Unit`). -/
theorem whitened_secondary_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (hmW : Measurable W) :
    Measurable (fun q (_ : Unit) ↦ whitenedSecondary Z X (G q) (W q)) := by
  have hv := RandomLMMOracle.relative_covariance_measurable (fun _ : (ι → ℝ) × ℝ ↦ Z)
    G measurable_const hmG
  have hsq := RandomLMMWhitening.matrix_sqrt_measurable.comp hv
  apply Measurable.of_eval
  intro _
  exact measurable_matrix_mul _ _ (measurable_matrix_mul _ _ hmW
    (ExactConditionalCalibrationFO.fitted_residual_measurable Z X G hmG)) hsq

/-- **Proposition `prop:exact-F`(b)** for a general whitener.  Model
`y = Xβ + Zb + σε` (any law of `(b, ε)`), a fresh draw `ξ ~ N(0, I)`
independent of `(b, ε)`, a feasible fit `q ↦ Ĝ ⪰ 0` and a whitener `q ↦ A`
measurable in the summaries with `A V̂ Aᵀ = I` and `A R = R`, full-rank `X`
(so that `I_X⁻¹` exists).  Conclusions: the conditional law of the Gaussian
secondary marks `J_F ξ` given the summaries is `H`; `H q` is the law of
`R ξ + E_F ζ` with independent standard Gaussian `ξ, ζ`; and for every `q`:
`E_F R = 0`, `J_F J_Fᵀ = Σ_F`, `Σ_F` symmetric and idempotent with `Σ_F R = R`,
`E_F E_Fᵀ = Σ_F − R`, `Σ_F − R ⪰ 0` and `Σ_F − R ⪯ I − R`. -/
theorem exact_F_secondary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hX : Function.Injective X.mulVec) (β : p → ℝ) (σ : ℝ) (b : Ω → κ → ℝ) (ε ξ : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε) (hmξ : Measurable ξ)
    (hξ : HasLaw ξ (standardNormalLaw ι) P) (hfresh : IndepFun (fun ω ↦ (b ω, ε ω)) ξ P)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (hmW : Measurable W)
    (hWV : ∀ q, W q * relativeCovariance Z (G q) * (W q).transpose = 1)
    (hW : ∀ q, W q * noiseProjection Z X = noiseProjection Z X) :
    let y := fun ω ↦ X *ᵥ β + Z *ᵥ b ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let H := secondaryKernel (fun q (_ : Unit) ↦ whitenedSecondary Z X (G q) (W q))
      (whitened_secondary_measurable Z X G hmG W hmW)
    (P.map (fun ω ↦ (Q ω, fun _ : Unit ↦ whitenedSecondary Z X (G (Q ω)) (W (Q ω)) *ᵥ ξ ω))).IsCondKernel
      H ∧
    (∀ q, H q = ((standardNormalLaw ι).prod (standardNormalLaw ι)).map
      (fun z : (ι → ℝ) × (ι → ℝ) ↦ fun _ : Unit ↦ noiseProjection Z X *ᵥ z.1 +
        (whitenedSecondary Z X (G q) (W q) - noiseProjection Z X) *ᵥ z.2)) ∧
    ∀ q,
      (whitenedSecondary Z X (G q) (W q) - noiseProjection Z X) * noiseProjection Z X = 0 ∧
      whitenedSecondary Z X (G q) (W q) * (whitenedSecondary Z X (G q) (W q)).transpose =
        1 - whitenedDesignProjector Z X (G q) (W q) ∧
      (1 - whitenedDesignProjector Z X (G q) (W q)).transpose =
        1 - whitenedDesignProjector Z X (G q) (W q) ∧
      (1 - whitenedDesignProjector Z X (G q) (W q)) *
        (1 - whitenedDesignProjector Z X (G q) (W q)) =
        1 - whitenedDesignProjector Z X (G q) (W q) ∧
      (1 - whitenedDesignProjector Z X (G q) (W q)) * noiseProjection Z X = noiseProjection Z X ∧
      (whitenedSecondary Z X (G q) (W q) - noiseProjection Z X) *
        (whitenedSecondary Z X (G q) (W q) - noiseProjection Z X).transpose =
        1 - whitenedDesignProjector Z X (G q) (W q) - noiseProjection Z X ∧
      (1 - whitenedDesignProjector Z X (G q) (W q) - noiseProjection Z X).PosSemidef ∧
      1 - whitenedDesignProjector Z X (G q) (W q) - noiseProjection Z X ≤
        1 - noiseProjection Z X := by
  intro y Q H
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hQ : Measurable Q := (summary_measurable Z X).comp hy
  have hfun : Measurable (fun z : (κ → ℝ) × (ι → ℝ) ↦
      summary Z X (X *ᵥ β + Z *ᵥ z.1 + σ • z.2)) :=
    (summary_measurable Z X).comp (by fun_prop)
  have hQξ : IndepFun Q ξ P := hfresh.comp hfun measurable_id
  have hRt : (noiseProjection Z X).transpose = noiseProjection Z X :=
    GeneralProjection.residual_matrix_symmetric _
  have hRR : noiseProjection Z X * noiseProjection Z X = noiseProjection Z X :=
    GeneralProjection.residual_matrix_idempotent _
  have hJR : ∀ q (_ : Unit), whitenedSecondary Z X (G q) (W q) * noiseProjection Z X =
      noiseProjection Z X :=
    fun q _ ↦ (general_whitener_secondary Z X (G q) (hG q) hX (W q) (hWV q) (hW q)).1
  refine ⟨?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · exact actual_secondary_conditional_kernel P Q ξ hQ hmξ hξ hQξ _
      (whitened_secondary_measurable Z X G hmG W hmW)
  · exact secondary_kernel_split (noiseProjection Z X) hRt hRR _
      (whitened_secondary_measurable Z X G hmG W hmW) hJR q
  · obtain ⟨hJR', hRJ, hgram, hPt, hPP, he, hp, -, hl⟩ :=
      general_whitener_secondary Z X (G q) (hG q) hX (W q) (hWV q) (hW q)
    have hJtR : (whitenedSecondary Z X (G q) (W q)).transpose * noiseProjection Z X =
        noiseProjection Z X := by
      simpa only [Matrix.transpose_mul, hRt] using congrArg Matrix.transpose hRJ
    refine ⟨extra_annihilates_noise _ _ hRR hJR', hgram, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_sub, Matrix.transpose_one, hPt]
    · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
    · rw [← hgram, Matrix.mul_assoc, hJtR, hJR']
    · rw [he, hgram]
    · rw [← hgram]
      exact hp
    · rw [← hgram]
      exact hl

end ExactSecondary
end EP

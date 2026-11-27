import ResidualProcesses.GLSCovariance
import ResidualProcesses.LMMConditionalLaw

/-! Exact conditional simulation for the corrected GLS projection.
The conditioning variables include the fitted coefficient and the entire
finite family of fitted orderings. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace GLSConditionalLaw

open GeneralProjection GeneralPenrose LMMOracle LMMConditionalLaw
open GaussianMatrixTransforms GLSProjections

variable {ι κ p s : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype s]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

noncomputable def fittedSummary (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (ΛS : s → Matrix κ κ ℝ) (β : p → ℝ)
    (r : ι → ℝ) : (p → ℝ) × (s → ι → ℝ) :=
  (β+estimator X (relativeCovariance G Λ) *ᵥ r,
    fun j ↦ X *ᵥ β+fittedOrderingMap G X Λ (ΛS j) *ᵥ r)

omit [Fintype s] [DecidableEq κ] in
theorem fitted_summary_measurable (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (ΛS : s → Matrix κ κ ℝ) (β : p → ℝ) :
    Measurable (fittedSummary G X Λ ΛS β) := by
  unfold fittedSummary
  fun_prop

omit [Fintype s] [DecidableEq κ] in
theorem fitted_summary_identity (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (ΛS : s → Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (hX : Function.Injective X.mulVec) (β : p → ℝ) (r : ι → ℝ) :
    let βhat := estimator X (relativeCovariance G Λ) *ᵥ (X *ᵥ β+r)
    fittedSummary G X Λ ΛS β r =
      (βhat,fun j ↦ X *ᵥ βhat+predictor G Λ (ΛS j) *ᵥ (X *ᵥ β+r-X *ᵥ βhat)) := by
  intro βhat
  have hβ : βhat = β+estimator X (relativeCovariance G Λ) *ᵥ r := by
    dsimp [βhat]
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,
      estimator_left_inverse X _ hX (relative_covariance_posDef G Λ hΛ),Matrix.one_mulVec]
  rw [hβ]
  apply Prod.ext
  · rfl
  funext j
  simp only [fittedSummary,fittedOrderingMap,GLSProjections.residual,
    Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_sub]
  abel

/-- Both displayed Moore--Penrose transformations of the actual GLS
residual equal the same corrected residual, including dependent columns
in the combined random/fixed design. -/
theorem actual_gls_residual_identity (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (hX : Function.Injective X.mulVec)
    (β : p → ℝ) (r : ι → ℝ) (σ : ℝ) :
    let V := relativeCovariance G Λ
    let βhat := estimator X V *ᵥ (X *ᵥ β+r)
    let rhat := X *ᵥ β+r-X *ᵥ βhat
    let P1 := 1-Matrix.fromCols G X*pseudoinverse (Matrix.fromCols G X)
    let RG := residual X V*G
    let P2 := 1-RG*pseudoinverse RG
    (σ⁻¹ • P1) *ᵥ rhat = (σ⁻¹ • combinedProjection G X) *ᵥ r ∧
    (σ⁻¹ • P2) *ᵥ rhat = (σ⁻¹ • combinedProjection G X) *ᵥ r := by
  intro V βhat rhat P1 RG P2
  have hβ : βhat = β+estimator X V *ᵥ r := by
    dsimp [βhat]
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,
      estimator_left_inverse X V hX (relative_covariance_posDef G Λ hΛ),Matrix.one_mulVec]
  have hr : rhat = residual X V *ᵥ r := by
    dsimp [rhat]
    rw [hβ,Matrix.mulVec_add,GLSProjections.residual,Matrix.sub_mulVec,
      Matrix.one_mulVec,← Matrix.mulVec_mulVec]
    abel
  have h1 : P1 = combinedProjection G X := (residual_pseudoinverse_formula _).symm
  have h2 : P2 = residualMatrix (residual X V*G) := (residual_pseudoinverse_formula _).symm
  obtain ⟨hi1,hi2⟩ := alternative_projection_identity G X Λ hΛ hX
  rw [hr,h1,h2]
  constructor
  · rw [Matrix.smul_mulVec,Matrix.mulVec_mulVec,hi1,Matrix.smul_mulVec]
  · rw [Matrix.smul_mulVec,Matrix.mulVec_mulVec,hi2,Matrix.smul_mulVec]

theorem corrected_joint_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (r : Ω → ι → ℝ) (hmr : Measurable r) (hr : HasGaussianLaw r P)
    (hmean : ∀ i, (∫ ω, r ω i ∂P) = 0)
    (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ : Matrix κ κ ℝ)
    (ΛS : s → Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ) (hσ : σ ≠ 0) (β : p → ℝ)
    (hcov : covarianceMatrix r P = σ^2 • relativeCovariance G Λ)
    (ξ : ι → Ω' → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P') :
    HasLaw (fun ω ↦ (fittedSummary G X Λ ΛS β (r ω),(σ⁻¹ • combinedProjection G X) *ᵥ r ω))
      ((P.map (fun ω ↦ fittedSummary G X Λ ΛS β (r ω))).prod
        (P'.map (fun ω ↦ combinedProjection G X *ᵥ (fun i ↦ ξ i ω)))) P := by
  have hmU := (fitted_summary_measurable G X Λ ΛS β).comp hmr
  have hz := corrected_residual_law r hmr hr hmean G X Λ σ hσ hcov ξ hmξ hiξ hξ
  exact (corrected_residual_fitted_joint_independent r hr G X Λ ΛS hΛ σ β hcov).symm.hasLaw_prod
    (hasLaw_map hmU.aemeasurable) ⟨hz.aemeasurable_fst,hz.map_eq⟩

/-- P1 times fresh standard normals is a genuine conditional mark law
given the fitted summaries, rather than just a matching covariance. -/
theorem corrected_conditional_kernel
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (r : Ω → ι → ℝ) (hmr : Measurable r) (hr : HasGaussianLaw r P)
    (hmean : ∀ i, (∫ ω, r ω i ∂P) = 0)
    (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ : Matrix κ κ ℝ)
    (ΛS : s → Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ) (hσ : σ ≠ 0) (β : p → ℝ)
    (hcov : covarianceMatrix r P = σ^2 • relativeCovariance G Λ)
    (ξ : ι → Ω' → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P') :
    (P.map (fun ω ↦ (fittedSummary G X Λ ΛS β (r ω),
      (σ⁻¹ • combinedProjection G X) *ᵥ r ω))).IsCondKernel
        (Kernel.const ((p → ℝ) × (s → ι → ℝ))
          (P'.map (fun ω ↦ combinedProjection G X *ᵥ (fun i ↦ ξ i ω)))) := by
  have hLaw := corrected_joint_law r hmr hr hmean G X Λ ΛS hΛ σ hσ β hcov ξ hmξ hiξ hξ
  have hmU := (fitted_summary_measurable G X Λ ΛS β).comp hmr
  have hmZ : Measurable (fun ω ↦ combinedProjection G X *ᵥ (fun i ↦ ξ i ω)) :=
    (combinedProjection G X).mulVecLin.toContinuousLinearMap.continuous.measurable.comp
      (Measurable.of_eval hmξ)
  have : IsProbabilityMeasure (P.map (fun ω ↦ fittedSummary G X Λ ΛS β (r ω))) :=
    (Measure.isProbabilityMeasure_map_iff hmU.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P'.map (fun ω ↦ combinedProjection G X *ᵥ (fun i ↦ ξ i ω))) :=
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).mpr inferInstance
  rw [hLaw.map_eq]
  constructor
  rw [Measure.fst_prod,Measure.compProd_const]

end GLSConditionalLaw
end ResidualProcesses

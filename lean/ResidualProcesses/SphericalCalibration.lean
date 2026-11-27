import ResidualProcesses.ProjectedScaleKernel
import ResidualProcesses.SphericalRankCalibration

/-! Complete finite-sample spherical calibration from the original sampling
model, summary-measurable fitting and actual fitted O reference matrices.
Only smoothing scales of one ordering/statistic share the reference row. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false

namespace ResidualProcesses
namespace SphericalCalibration

open ProjectedLikelihood PredictionMatrices LikelihoodSummaries GaussianSubspaces
  ProjectedConditional SphericalDiagnosticDraw ConditionalParameterMaps
  RandomLMMKernels ProjectedStatisticKernel ConditionalDiagnosticAssembly
  VectorReferenceKernel

variable {J : Type*} [Fintype J] [Nonempty J]

set_option maxHeartbeats 800000 in
/-- The original primary law and the normalized actual fitted Gaussian O
references yield conservative finite-sample ranks, allowing all ties and
without covariance consistency, rank growth or grid nondegeneracy. -/
theorem actual_spherical_calibration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n q p : ℕ}
    (useCvM : Bool) (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin q) (Fin p) ℝ) (hX : X=Z*H) (hR : 0 < noiseDimension Z X)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (b : Ω → Fin q → ℝ) (ε : Ω → Fin n → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw (Fin n)) P) (hbε : IndepFun b ε P)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t) (htpos : ∀ v, 0 < t v)
    (G : ((Fin n → ℝ) × ℝ) → Matrix (Fin q) (Fin q) ℝ) (hG : ∀ v, (G v).PosSemidef)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let T := fun ω j ↦ statistic useCvM (w (Q ω) j)
      ((Real.sqrt (t (Q ω)))⁻¹ • (DiagnosticDecomposition.diagnosticO Z X (G (Q ω)) *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω,T ω))
    let K := ProjectedScaleKernel.primaryKernel useCvM Z X t ht w hw
    M.IsCondKernel K ∧
    (∀ v, K v=(standardNormalLaw (Fin n)).map (fun z ↦ fun j ↦
      statistic useCvM (w v j)
        ((Real.sqrt v.2/(Real.sqrt (t v)*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖)) •
          (DiagnosticCovariance.secondaryO Z X (G v) *ᵥ z)))) ∧
    (∀ v B α, 0 ≤ α → α ≤ 1 →
      (K v |>.prod (Measure.pi (fun _ : Fin B ↦ K v))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 →
      ((M ⊗ₘ (rows K B).prodMkRight (J → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((Fin n → ℝ) × ℝ) × (J → ℝ)) × (Fin B → J → ℝ) ≃ᵐ
          ((Fin n → ℝ) × ℝ) × ((J → ℝ) × (Fin B → J → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) := by
  intro y Q T M K
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  haveI : IsMarkovKernel K := inferInstance
  have he ω : (Real.sqrt (t (Q ω)))⁻¹ • (DiagnosticDecomposition.diagnosticO Z X (G (Q ω)) *ᵥ y ω)=
      (Real.sqrt (t (Q ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω) :=
    contained_O_marks Z X H hX _ _ _
  have hT : T=fun ω j ↦ statistic useCvM (w (Q ω) j)
      ((Real.sqrt (t (Q ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω)) := by
    funext ω j
    exact congrArg (statistic useCvM (w (Q ω) j)) (he ω)
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hQ : Measurable Q := (summary_measurable Z X).comp hy
  have hmark : Measurable (fun ω ↦ (Real.sqrt (t (Q ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω)) := by
    exact (Real.continuous_sqrt.measurable.comp (ht.comp hQ)).inv.smul
      (MatrixMeasurability.measurable_mulVec _ _ measurable_const hy)
  have hTm : Measurable T := by
    rw [hT]
    apply Measurable.of_eval
    intro j
    have hf : Measurable (fun ω ↦ fun a ↦ (Real.sqrt (n : ℝ))⁻¹*
        (w (Q ω) j a ⬝ᵥ ((Real.sqrt (t (Q ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω)))) := by
      apply Measurable.of_eval
      intro a
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro i hi
      exact (((measurable_pi_apply i).comp ((measurable_pi_apply a).comp
        ((measurable_pi_apply j).comp (hw.comp hQ)))).mul ((measurable_pi_apply i).comp hmark))
    cases useCvM
    · exact hf.norm
    · exact Real.continuous_sqrt.measurable.comp
        ((Finset.measurable_sum _ (fun a _ ↦ ((measurable_pi_apply a).comp hf).pow_const 2)).div_const _)
  haveI : IsProbabilityMeasure M := ⟨by
    change (P.map (fun ω ↦ (Q ω,T ω))) Set.univ=1
    rw [Measure.map_apply (hQ.prodMk hTm) MeasurableSet.univ]
    simp⟩
  have hkernel : M.IsCondKernel K := by
    dsimp only [M]
    rw [hT]
    exact ProjectedScaleKernel.actual_primary_kernel P useCvM Z X hR β σ hσ.le b ε hmb hmε hε hbε t ht w hw
  refine ⟨hkernel,?_,?_,?_⟩
  · intro v
    haveI : IsMarkovKernel (markKernel Z X (fun v ↦ Real.sqrt (t v))
        (Real.continuous_sqrt.measurable.comp ht)) := by unfold markKernel; infer_instance
    have hm : Measurable (fun z ↦ fun j ↦ statistic useCvM (w v j) z) :=
      Measurable.of_eval (fun j ↦ ProjectedStatisticKernel.fixed_statistic_measurable useCvM (w v j))
    have hdraw : Measurable (fun z : Fin n → ℝ ↦
        (Real.sqrt v.2/(Real.sqrt (t v)*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖)) •
          (noiseProjection Z X *ᵥ z)) := by fun_prop
    dsimp only [K]
    rw [ProjectedScaleKernel.primaryKernel,parameter_map_apply,mark_kernel_gaussian,
      Measure.map_map hm hdraw,contained_O_secondary Z X H hX (G v) (hG v)]
    rfl
  · intro v B α hα hα1
    exact SphericalRankCalibration.pvalue_conservative (K v) B α hα hα1
  · intro B α hα hα1
    rw [original_joint_with_references M K K hkernel B]
    exact SphericalRankCalibration.unconditional_conservative M.fst K B α hα hα1

end SphericalCalibration
end ResidualProcesses

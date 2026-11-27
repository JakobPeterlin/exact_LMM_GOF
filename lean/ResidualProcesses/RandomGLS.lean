import ResidualProcesses.GLSConditionalLaw
import ResidualProcesses.LMMOriginalSpace

/-! The corrected GLS conditional law on the original probability
space, allowing measurable random designs and changing combined ranks. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped Real

namespace ResidualProcesses
namespace RandomGLS

open GLSProjections GLSConditionalLaw GeneralProjection GaussianMatrixTransforms
open LMMOracle RandomLMMOracle RandomLMMKernels ConditionalParameterMaps MatrixMeasurability

variable {E Ω ι κ p s : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  [Fintype ι] [Fintype κ] [Fintype p] [Fintype s]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

omit [Fintype ι] [Fintype κ] [Fintype p] [DecidableEq ι] [DecidableEq κ] [DecidableEq p] in
theorem augmented_design_measurable (G : E → Matrix ι κ ℝ) (X : E → Matrix ι p ℝ)
    (hG : Measurable G) (hX : Measurable X) :
    Measurable (fun e ↦ Matrix.fromCols (G e) (X e)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  rintro (j|j)
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hG)
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hX)

theorem estimator_measurable (X : E → Matrix ι p ℝ) (V : E → Matrix ι ι ℝ)
    (hX : Measurable X) (hV : Measurable V) : Measurable (fun e ↦ estimator (X e) (V e)) := by
  have ht : Measurable (fun e ↦ (X e).transpose) := by fun_prop
  have hi := measurable_inverse V hV
  have hJ := measurable_matrix_mul _ _ (measurable_matrix_mul _ _ ht hi) hX
  exact measurable_matrix_mul _ _
    (measurable_matrix_mul _ _ (measurable_inverse _ hJ) ht) hi

noncomputable def summary (G : E → Matrix ι κ ℝ) (X : E → Matrix ι p ℝ)
    (Λ : E → Matrix κ κ ℝ) (ΛS : s → E → Matrix κ κ ℝ)
    (β : p → ℝ) (r : E × Ω → ι → ℝ) (q : E × Ω) : (p → ℝ) × (s → ι → ℝ) :=
  fittedSummary (G q.1) (X q.1) (Λ q.1) (fun j ↦ ΛS j q.1) β (r q)

omit [Fintype s] [DecidableEq κ] in
theorem summary_measurable (G : E → Matrix ι κ ℝ) (X : E → Matrix ι p ℝ)
    (Λ : E → Matrix κ κ ℝ) (ΛS : s → E → Matrix κ κ ℝ)
    (β : p → ℝ) (r : E × Ω → ι → ℝ)
    (hG : Measurable G) (hX : Measurable X) (hΛ : Measurable Λ)
    (hΛS : ∀ j, Measurable (ΛS j)) (hr : Measurable r) :
    Measurable (summary G X Λ ΛS β r) := by
  have hV := relative_covariance_measurable G Λ hG hΛ
  have hD := estimator_measurable X _ hX hV
  have hM := measurable_matrix_mul X _ hX hD
  have hR : Measurable (fun e ↦ residual (X e) (relativeCovariance (G e) (Λ e))) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact measurable_const.sub ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM))
  have hO (j : s) : Measurable (fun e ↦ fittedOrderingMap (G e) (X e) (Λ e) (ΛS j e)) := by
    have hm := measurable_matrix_mul _ _ (predictor_measurable G Λ (ΛS j) hG hΛ (hΛS j)) hR
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hM)).add
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hm))
  apply Measurable.prodMk
  · exact measurable_const.add (measurable_mulVec _ _ (hD.comp measurable_fst) hr)
  · apply Measurable.of_eval
    intro j
    exact (measurable_mulVec _ _ (hX.comp measurable_fst) measurable_const).add
      (measurable_mulVec _ _ ((hO j).comp measurable_fst) hr)

/-- The design-dependent projected-normal kernel disintegrates the
corrected residual given both design and all fitted summaries. -/
theorem random_design_conditional_kernel
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (G : E → Matrix ι κ ℝ) (X : E → Matrix ι p ℝ)
    (Λ : E → Matrix κ κ ℝ) (ΛS : s → E → Matrix κ κ ℝ)
    (σ : E → ℝ) (β : p → ℝ) (r : E × Ω → ι → ℝ)
    (hG : Measurable G) (hX : Measurable X) (hΛ : Measurable Λ)
    (hΛS : ∀ j, Measurable (ΛS j)) (hσ : Measurable σ) (hmr : Measurable r)
    (hmodel : ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ σ e ≠ 0 ∧
      HasGaussianLaw (fun ω ↦ r (e,ω)) (η e) ∧
      (∀ i, (∫ ω, r (e,ω) i ∂η e) = 0) ∧
      covarianceMatrix (fun ω ↦ r (e,ω)) (η e) = (σ e)^2 • relativeCovariance (G e) (Λ e)) :
    ((ν ⊗ₘ η).map (fun q ↦ ((q.1,summary G X Λ ΛS β r q),
      ((σ q.1)⁻¹ • combinedProjection (G q.1) (X q.1)) *ᵥ r q))).IsCondKernel
      ((normalMarkKernel (fun e ↦ Matrix.fromCols (G e) (X e))
        (augmented_design_measurable G X hG hX)).prodMkRight ((p → ℝ) × (s → ι → ℝ))) := by
  let GX := fun e ↦ Matrix.fromCols (G e) (X e)
  have hGX := augmented_design_measurable G X hG hX
  have hu := summary_measurable G X Λ ΛS β r hG hX hΛ hΛS hmr
  have hz := marks_measurable GX σ r hGX hσ hmr
  let K := parameterMap η (summary G X Λ ΛS β r) hu
  apply transformed_disintegration ν η _ _ hu hz K (normalMarkKernel GX hGX)
  filter_upwards [hmodel] with e he
  obtain ⟨hΛe,hσe,hre,hmeane,hcove⟩ := he
  rw [parameter_map_apply,Kernel.prod_apply,normal_mark_kernel_apply]
  change (η e).map (fun ω ↦ (summary G X Λ ΛS β r (e,ω),marks GX σ r (e,ω))) =
    (parameterMap η (summary G X Λ ΛS β r) hu e).prod _
  rw [parameter_map_apply]
  exact (corrected_joint_law (fun ω ↦ r (e,ω))
    (hmr.comp (measurable_const.prodMk measurable_id)) hre hmeane
    (G e) (X e) (Λ e) (fun j ↦ ΛS j e) hΛe (σ e) hσe β hcove
    (fun i (z : ι → ℝ) ↦ z i) (fun i ↦ measurable_pi_apply i)
    (standard_normal_independent ι) standard_normal_coordinate_law).map_eq

/-- The preceding kernel is transported through the actual conditional
distribution of the observed residual given its random design. -/
theorem original_sample_conditional_kernel
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → E) (r : Ω → ι → ℝ)
    (hmD : Measurable D) (hmr : Measurable r)
    (G : E → Matrix ι κ ℝ) (X : E → Matrix ι p ℝ)
    (Λ : E → Matrix κ κ ℝ) (ΛS : s → E → Matrix κ κ ℝ)
    (σ : E → ℝ) (β : p → ℝ)
    (hG : Measurable G) (hX : Measurable X) (hΛ : Measurable Λ)
    (hΛS : ∀ j, Measurable (ΛS j)) (hσ : Measurable σ)
    (hmodel : ∀ᵐ e ∂P.map D, (Λ e).PosSemidef ∧ σ e ≠ 0 ∧
      HasGaussianLaw id (condDistrib r D P e) ∧
      (∀ i, (∫ v : ι → ℝ, v i ∂condDistrib r D P e) = 0) ∧
      covarianceMatrix id (condDistrib r D P e) = (σ e)^2 • relativeCovariance (G e) (Λ e)) :
    (P.map (fun ω ↦ ((D ω,fittedSummary (G (D ω)) (X (D ω)) (Λ (D ω))
        (fun j ↦ ΛS j (D ω)) β (r ω)),
      ((σ (D ω))⁻¹ • combinedProjection (G (D ω)) (X (D ω))) *ᵥ r ω))).IsCondKernel
        ((normalMarkKernel (fun e ↦ Matrix.fromCols (G e) (X e))
          (augmented_design_measurable G X hG hX)).prodMkRight ((p → ℝ) × (s → ι → ℝ))) := by
  have : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hmD.aemeasurable).mpr inferInstance
  have h := random_design_conditional_kernel (P.map D) (condDistrib r D P)
    G X Λ ΛS σ β Prod.snd hG hX hΛ hΛS hσ measurable_snd hmodel
  rw [compProd_map_condDistrib hmD.aemeasurable hmr.aemeasurable] at h
  have hu := summary_measurable G X Λ ΛS β (Prod.snd : E × (ι → ℝ) → ι → ℝ)
    hG hX hΛ hΛS measurable_snd
  have hz := marks_measurable (fun e ↦ Matrix.fromCols (G e) (X e)) σ
    (Prod.snd : E × (ι → ℝ) → ι → ℝ)
    (augmented_design_measurable G X hG hX) hσ measurable_snd
  change Measurable (fun q : E × (ι → ℝ) ↦
    ((σ q.1)⁻¹ • combinedProjection (G q.1) (X q.1)) *ᵥ q.2) at hz
  rw [Measure.map_map ((measurable_fst.prodMk hu).prodMk hz) (hmD.prodMk hmr)] at h
  exact h

end RandomGLS
end ResidualProcesses

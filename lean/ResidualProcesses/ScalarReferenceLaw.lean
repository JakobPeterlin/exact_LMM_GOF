import ResidualProcesses.SingleRankReplacement

/-! Scalar-law transport for a primary sample and independent reference
vectors, with the actual plus-one rank convention. -/
open MeasureTheory ProbabilityTheory Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarReferenceLaw
open SingleRankReplacement DataDrivenRanks FiniteRankCalibration
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Independent Gaussian vector draws may be replaced by their scalar
contrast laws, while retaining the full original primary data distribution. -/
theorem product_draw (P : Measure Ω) (Q : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → ℝ) (T : Ξ → ℝ) (hX : Measurable X) (hT : Measurable T)
    (ρ : Measure ℝ) (hρ : HasLaw T ρ Q) (B : ℕ) :
    HasLaw (fun z : Ω × (Fin B → Ξ) ↦ (X z.1,fun b ↦ T (z.2 b)))
      ((P.map X).prod (Measure.pi (fun _ : Fin B ↦ ρ)))
      (P.prod (Measure.pi (fun _ : Fin B ↦ Q))) := by
  have hm : Measurable (fun z : Fin B → Ξ ↦ fun b ↦ T (z b)) :=
    Measurable.of_eval (fun b ↦ hT.comp (measurable_pi_apply b))
  refine ⟨(hX.prodMap hm).aemeasurable,?_⟩
  rw [← hρ.map_eq,← Measure.pi_map_pi (fun _ : Fin B ↦ hT.aemeasurable),Measure.map_prod_map P _ hX hm]
  rfl

/-- Exact probability transport, including ties and the plus-one primary. -/
theorem rank_probability (P : Measure Ω) (Q : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → ℝ) (T : Ξ → ℝ) (hX : Measurable X) (hT : Measurable T)
    (ρ : Measure ℝ) (hρ : HasLaw T ρ Q) (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    (P.prod (Measure.pi (fun _ : Fin B ↦ Q))).real
      {z | rank (fun b : Fin (B+1) ↦ -((Fin.cons (X z.1) (fun i ↦ T (z.2 i)) : Fin (B+1) → ℝ) b)) 0 ≤ k}=
    ((P.map X).prod (Measure.pi (fun _ : Fin B ↦ ρ))).real (SingleRankReplacement.rejection B k) := by
  have hh := (product_draw P Q X T hX hT ρ hρ B).measureReal_eq
    (p := fun z ↦ z ∈ SingleRankReplacement.rejection B k) (rejection_measurable B k hk hkB)
  simpa only [SingleRankReplacement.rejection,Set.mem_ofPred_eq,plus_one_count,Fin.cons_zero,Fin.cons_succ] using hh
end ScalarReferenceLaw
end ResidualProcesses

import ResidualProcesses.VectorReferenceKernel
import ResidualProcesses.FiniteRankCalibration

/-! Finite-sample conservative calibration with identically distributed rows,
including ties and any finite smoothing-scale family of one statistic.
No atomlessness or asymptotic assumption is imposed. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
set_option autoImplicit false

namespace ResidualProcesses
namespace SphericalRankCalibration

open DataDrivenRanks FiniteRankCalibration ScaleRankStability VectorReferenceKernel

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The separate primary/reference experiment inherits the iid conservative
rank bound even when all rows or scale scores tie. -/
theorem product_conservative (ν : Measure (J → ℝ)) [IsProbabilityMeasure ν]
    (B k : ℕ) (hk : k ≤ B+1) :
    (B+1 : ℕ)*(ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real
      (ScaleRankLaw.rejection B k) ≤ (k : ℝ) := by
  have hh := iid_rank_conservative (r := Fin (B+1)) ν scaleScore scale_score_measurable
    scale_score_equivariant 0 k (by simpa using hk)
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ ν) 0).hasLaw
  have he := hs.measure_eq (p := fun z : (J → ℝ) × (Fin B → J → ℝ) ↦
    z ∈ ScaleRankLaw.rejection B k) (ScaleRankLaw.rejection_measurable B k)
  have harr (z : Fin (B+1) → J → ℝ) : array B (z 0) (fun b ↦ z b.succ)=z := by
    funext b
    refine Fin.cases ?_ (fun j ↦ ?_) b <;> rfl
  change (Measure.pi (fun _ : Fin (B+1) ↦ ν))
    {z | rank (scaleScore (array B (z 0) (fun b ↦ z b.succ))) 0 ≤ k}=_ at he
  simp only [harr] at he
  simp only [Fintype.card_fin] at hh
  rw [he] at hh
  have hh' := ENNReal.toReal_mono (by finiteness) hh
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,Measure.real,Set.setOf_mem_eq] using hh'

/-- The implemented plus-one p-value has the exact natural-floor cutoff. -/
theorem pvalue_conservative (ν : Measure (J → ℝ)) [IsProbabilityMeasure ν]
    (B : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real
      {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ) := by
  have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
  have hf := Nat.floor_le (mul_nonneg hα hN.le)
  have hk : ⌊α*(B+1 : ℕ)⌋₊ ≤ B+1 := by
    have hh : (⌊α*(B+1 : ℕ)⌋₊ : ℝ) ≤ (B+1 : ℕ) :=
      hf.trans (by nlinarith)
    exact_mod_cast hh
  have he : {z : (J → ℝ) × (Fin B → J → ℝ) | ScaleRankLaw.pvalue B z ≤ α}=
      ScaleRankLaw.rejection B ⌊α*(B+1 : ℕ)⌋₊ := by
    ext z
    exact (div_le_iff₀ hN).trans (Nat.le_floor_iff (mul_nonneg hα hN.le)).symm
  rw [he]
  exact (le_div_iff₀ hN).mpr (by
    simpa only [mul_comm] using product_conservative ν B ⌊α*(B+1 : ℕ)⌋₊ hk)

/-- Integrating the conditional iid bound preserves exact conservatism. -/
theorem unconditional_conservative {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (K : Kernel E (J → ℝ)) [IsMarkovKernel K]
    (B : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    (P ⊗ₘ experiment K K B).real {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤
      (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ) := by
  let S := {z : (J → ℝ) × (Fin B → J → ℝ) | ScaleRankLaw.pvalue B z ≤ α}
  have hS : MeasurableSet S := measurableSet_le (ScaleRankLaw.pvalue_measurable B) measurable_const
  change (P ⊗ₘ experiment K K B).real {z | z.2 ∈ S} ≤ _
  rw [unconditional_event P K K B S hS]
  have hm := event_probability_measurable K K B S hS
  have hi : Integrable (fun e ↦ ((K e).prod (Measure.pi (fun _ : Fin B ↦ K e))).real S) P :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun e ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one))
  have hh := integral_mono hi (integrable_const ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)))
    (fun e ↦ pvalue_conservative (K e) B α hα hα1)
  simpa using hh

/-- With one smoothing column the symmetric rule is exactly the ordinary
plus-one upper-tail rank, including ties. -/
theorem single_scale_pvalue (B : ℕ) (x : ℝ) (v : Fin B → ℝ) :
    ScaleRankLaw.pvalue B ((fun _ : Unit ↦ x),(fun b _ ↦ v b))=
      ((1+(Finset.univ.filter (fun b ↦ x ≤ v b)).card : ℕ) : ℝ)/(B+1 : ℕ) := by
  have hw (b : Fin (B+1)) (j : Unit) :
      array B (fun _ : Unit ↦ x) (fun b _ ↦ v b) b j=(Fin.cons x v : Fin (B+1) → ℝ) b := by
    refine Fin.cases ?_ (fun k ↦ ?_) b <;> rfl
  have hs : scaleScore (array B (fun _ : Unit ↦ x) (fun b _ ↦ v b))=
      (fun b ↦ (rank (fun i ↦ -(Fin.cons x v : Fin (B+1) → ℝ) i) b : ℝ)) := by
    funext b
    simp only [scaleScore,hw,Finset.inf'_const]
  rw [ScaleRankLaw.pvalue,hs,rank_of_rank,plus_one_count]
  rfl

end SphericalRankCalibration
end ResidualProcesses

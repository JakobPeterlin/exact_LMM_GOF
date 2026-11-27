import EPSupTransfer
import Mathlib.MeasureTheory.Integral.Layercake

/-! Lévy's finite maximal inequality, using reflection after the first
crossing. The reflections may depend on the crossing index, so no stopping
time or Brownian motion construction is needed. -/
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace EP
namespace Reflection
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype K]
  [LinearOrder K] [Nonempty K]

def firstHit (S : K → Ω → ℝ) (t : ℝ) (k : K) : Set Ω :=
  {ω | t < |S k ω| ∧ ∀ j<k, |S j ω| ≤ t}

theorem hit_measurable (S : K → Ω → ℝ) (hs : ∀ k, Measurable (S k)) (t : ℝ) (k : K) :
    MeasurableSet (firstHit S t k) := by
  apply MeasurableSet.inter (measurableSet_lt measurable_const (hs k).abs)
  have he : {ω | ∀ j<k, |S j ω| ≤ t} = ⋂ j, ⋂ (_ : j<k), {ω | |S j ω| ≤ t} := by ext; simp
  change MeasurableSet {ω | ∀ j<k, |S j ω| ≤ t}
  rw [he]
  exact MeasurableSet.iInter (fun j ↦ MeasurableSet.iInter
    (fun _ : j<k ↦ measurableSet_le (hs j).abs measurable_const))

theorem tail (S : K → Ω → ℝ) (hs : ∀ k, Measurable (S k)) (Z : Ω → ℝ) (hz : Measurable Z)
    (flip : K → Ω → Ω) (mp : ∀ k, MeasurePreserving (flip k) P P)
    (past : ∀ j k, j≤k → ∀ ω, S j (flip k ω)=S j ω)
    (last : ∀ k ω, Z (flip k ω)=2*S k ω-Z ω) (t : ℝ) :
    P {ω | t < univ.sup' univ_nonempty (fun k ↦ |S k ω|)} ≤ 2*P {ω | t < |Z ω|} := by
  classical
  let A := firstHit S t
  let B := {ω | t < |Z ω|}
  have mb : MeasurableSet B := measurableSet_lt measurable_const hz.abs
  have split (k) : P (A k) ≤ 2*P (A k ∩ B) := by
    have sub : A k ⊆ (A k ∩ B) ∪ (flip k ⁻¹' (A k ∩ B)) := by
      intro ω h
      by_cases hB : ω ∈ B
      · exact Or.inl ⟨h,hB⟩
      apply Or.inr
      have ha : flip k ω ∈ A k := ⟨by simpa [past k k le_rfl] using h.1,
        fun j hj ↦ by simpa [past j k hj.le] using h.2 j hj⟩
      refine ⟨ha,?_⟩
      change t < |Z (flip k ω)|
      rw [last]
      by_contra! no
      have hz' : |Z ω| ≤ t := le_of_not_gt hB
      have tri := abs_add_le (2*S k ω-Z ω) (Z ω)
      rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
      linarith [h.1]
    apply (measure_mono sub).trans
    apply (measure_union_le _ _).trans
    rw [(mp k).measure_preimage ((hit_measurable S hs t k).inter mb).nullMeasurableSet,two_mul]
  have cover : {ω | t < univ.sup' univ_nonempty (fun k ↦ |S k ω|)} ⊆ ⋃ k, A k := by
    intro ω hh
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ |S k ω|)
    have hj' : t < |S j ω| := by simpa only [Set.mem_ofPred_eq,hj] using hh
    let hits := univ.filter (fun k ↦ t < |S k ω|)
    have ne : hits.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
    let k := hits.min' ne
    have hk := hits.min'_mem ne
    refine mem_iUnion.mpr ⟨k,(mem_filter.mp hk).2,?_⟩
    intro i hi
    by_contra! hh
    exact hi.not_ge (hits.min'_le _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have dis : Pairwise (fun i j ↦ Disjoint (A i ∩ B) (A j ∩ B)) := by
    intro i j h; apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne h with h|h
    · exact hi.1.1.not_ge (hj.1.2 i h)
    · exact hj.1.1.not_ge (hi.1.2 j h)
  calc _ ≤ P (⋃ k, A k) := measure_mono cover
       _ ≤ ∑ k, P (A k) := by simpa using measure_iUnion_le (μ:=P) A
       _ ≤ ∑ k, 2*P (A k ∩ B) := sum_le_sum (fun k _ ↦ split k)
       _ = 2*P (⋃ k, A k ∩ B) := by rw [← mul_sum,measure_iUnion dis
         (fun k ↦ (hit_measurable S hs t k).inter mb)]; simp
       _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono (iUnion_subset fun _ ↦ inter_subset_right)) (by positivity)

theorem second (S : K → Ω → ℝ) (hs : ∀ k, Measurable (S k)) (Z : Ω → ℝ) (hz : Measurable Z)
    (flip : K → Ω → Ω) (mp : ∀ k, MeasurePreserving (flip k) P P)
    (past : ∀ j k, j≤k → ∀ ω, S j (flip k ω)=S j ω)
    (last : ∀ k ω, Z (flip k ω)=2*S k ω-Z ω) :
    (∫⁻ ω, ENNReal.ofReal ((univ.sup' univ_nonempty (fun k ↦ |S k ω|))^2) ∂P) ≤
        2*(∫⁻ ω, ENNReal.ofReal (Z ω ^2) ∂P) := by
  let X := fun ω ↦ univ.sup' univ_nonempty (fun k ↦ |S k ω|)
  have hx ω : 0 ≤ X ω := (abs_nonneg _).trans
    (le_sup' (fun k ↦ |S k ω|) (mem_univ (Classical.arbitrary K)))
  have hm : Measurable X := by
    change Measurable (fun ω ↦ univ.sup' univ_nonempty (fun k ↦ |S k ω|))
    have eq : (fun ω ↦ univ.sup' univ_nonempty (fun k ↦ |S k ω|)) =
        univ.sup' univ_nonempty (fun k ω ↦ |S k ω|) := by funext ω; simp only [Finset.sup'_apply]
    rw [eq]; exact Finset.measurable_sup' univ_nonempty (fun k _ ↦ (hs k).abs)
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ (fun ω ↦ sq_nonneg (X ω))) (hm.pow_const 2).aemeasurable,
    lintegral_eq_lintegral_meas_lt P (ae_of_all _ (fun ω ↦ sq_nonneg (Z ω))) (hz.pow_const 2).aemeasurable,
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠∞)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have nn : 0≤t := le_of_lt ht
  have eq₁ : {ω | t < X ω^2} = {ω | Real.sqrt t < X ω} := by
    ext ω; exact (Real.sqrt_lt nn (hx ω)).symm
  have eq₂ : {ω | t < Z ω^2} = {ω | Real.sqrt t < |Z ω|} := by
    ext ω; change (t < Z ω^2) ↔ Real.sqrt t < |Z ω|; simpa only [sq_abs] using (Real.sqrt_lt nn (abs_nonneg (Z ω))).symm
  rw [eq₁,eq₂]; exact tail S hs Z hz flip mp past last _
end Reflection
end EP

import ResidualProcesses.BalancedDesign
import ResidualProcesses.PredictionMatrices

/-! Uniform group and pairwise intersection counts from the original
complete crossed layout with equal within-cell replication. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedCrossedCounts

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A coordinate fibre of a finite product has the exact complementary size. -/
theorem product_fiber_count (A : L → Type*) [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (l : L) (a : A l) :
    (∑ c : (l : L) → A l, if c l=a then (1 : ℝ) else 0)=
      (Fintype.card ((j : {j // j≠l}) → A j.val) : ℝ) := by
  let e := Equiv.piSplitAt l A
  rw [Fintype.sum_equiv e (fun c : (l : L) → A l ↦ if c l=a then (1 : ℝ) else 0) (fun c ↦ if c.1=a then (1 : ℝ) else 0) (fun _ ↦ rfl),Fintype.sum_prod_type]
  have hi (q : A l) : (∑ _c : (j : {j // j≠l}) → A j.val, if q=a then (1 : ℝ) else 0)=
      if q=a then (Fintype.card ((j : {j // j≠l}) → A j.val) : ℝ) else 0 := by
    by_cases hq : q=a <;> simp only [hq,ite_true,ite_false,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,mul_zero]
  change (∑ q : A l, ∑ _c : (j : {j // j≠l}) → A j.val, if q=a then (1 : ℝ) else 0)=_
  simp only [hi,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Dividing the total product size by the selected coordinate size gives
the same exact count; positivity excludes an empty coordinate. -/
theorem product_fiber_ratio (A : L → Type*) [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (l : L) (hl : 0 < Fintype.card (A l)) (a : A l) :
    (∑ c : (l : L) → A l, if c l=a then (1 : ℝ) else 0)=
      (Fintype.card ((l : L) → A l) : ℝ)/(Fintype.card (A l) : ℝ) := by
  rw [product_fiber_count]
  have hc := Fintype.card_congr (Equiv.piSplitAt l A)
  rw [Fintype.card_prod] at hc
  rw [hc,Nat.cast_mul]
  have hl' : (Fintype.card (A l) : ℝ)≠0 := by exact_mod_cast hl.ne'
  field_simp

/-- Distinct product coordinates have the exact balanced joint-fibre size. -/
theorem product_pair_ratio (A : L → Type*) [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (l r : L) (hlr : l≠r) (hl : 0 < Fintype.card (A l)) (hr : 0 < Fintype.card (A r))
    (a : A l) (b : A r) :
    (∑ c : (l : L) → A l, if c l=a ∧ c r=b then (1 : ℝ) else 0)=
      (Fintype.card ((l : L) → A l) : ℝ)/((Fintype.card (A l) : ℝ)*(Fintype.card (A r) : ℝ)) := by
  let e := Equiv.piSplitAt l A
  let r' : {j // j≠l} := ⟨r,Ne.symm hlr⟩
  rw [Fintype.sum_equiv e (fun c : (l : L) → A l ↦ if c l=a ∧ c r=b then (1 : ℝ) else 0) (fun c ↦ if c.1=a ∧ c.2 r'=b then (1 : ℝ) else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type,Finset.sum_comm]
  have he : (∑ c : (j : {j // j≠l}) → A j.val, ∑ q : A l,
      if q=a ∧ c r'=b then (1 : ℝ) else 0)=
      ∑ c : (j : {j // j≠l}) → A j.val, if c r'=b then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro c hc
    by_cases hh : c r'=b <;> simp [hh]
  rw [he,product_fiber_ratio (fun j : {j // j≠l} ↦ A j.val) r' hr]
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod] at hc
  rw [hc,Nat.cast_mul]
  have hl' : (Fintype.card (A l) : ℝ)≠0 := by exact_mod_cast hl.ne'
  have hr' : (Fintype.card (A r) : ℝ)≠0 := by exact_mod_cast hr.ne'
  dsimp only [r']
  field_simp

abbrev Obs (m : L → ℕ) (rep : ℕ) := BalancedDesign.Cells m × Fin rep
noncomputable def groupSize (m : L → ℕ) (rep : ℕ) (l : L) : ℝ :=
  (Fintype.card (Obs m rep) : ℝ)/(m l : ℝ)

/-- Every original group has the claimed n/m_l observations. -/
theorem group_count (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (l : L) (a : Fin (m l)) :
    (∑ i : Obs m rep, if i.1 l=a then (1 : ℝ) else 0)=groupSize m rep l := by
  rw [Fintype.sum_prod_type]
  have hi (c : BalancedDesign.Cells m) : (∑ _j : Fin rep, if c l=a then (1 : ℝ) else 0)=
      (rep : ℝ)*(if c l=a then 1 else 0) := by
    by_cases hc : c l=a <;> simp only [hc,ite_true,ite_false,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_zero]
  change (∑ c : BalancedDesign.Cells m, ∑ _j : Fin rep, if c l=a then (1 : ℝ) else 0)=_
  rw [show (∑ c : BalancedDesign.Cells m, ∑ _j : Fin rep, if c l=a then (1 : ℝ) else 0)=
      (rep : ℝ)*∑ c : BalancedDesign.Cells m, if c l=a then (1 : ℝ) else 0 from by simp only [hi,Finset.mul_sum]]
  rw [product_fiber_ratio (fun l ↦ Fin (m l)) l (by simpa using hm l)]
  simp only [groupSize,Obs,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

/-- Nonempty groups and positive replication imply positive group size. -/
theorem group_size_positive (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep) (l : L) :
    0 < groupSize m rep l := by
  letI : Nonempty (Obs m rep) := ⟨(fun j ↦ ⟨0,hm j⟩,⟨0,hrep⟩)⟩
  exact div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hm l)

/-- Every distinct-factor intersection has exactly k_l k_r/n observations,
including arbitrary relative growth of the group counts. -/
theorem pair_count (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l r : L) (hlr : l≠r) (a : Fin (m l)) (b : Fin (m r)) :
    (∑ i : Obs m rep, if i.1 l=a ∧ i.1 r=b then (1 : ℝ) else 0)=
      groupSize m rep l*groupSize m rep r/(Fintype.card (Obs m rep) : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hi (c : BalancedDesign.Cells m) : (∑ _j : Fin rep, if c l=a ∧ c r=b then (1 : ℝ) else 0)=
      (rep : ℝ)*(if c l=a ∧ c r=b then 1 else 0) := by
    by_cases hc : c l=a ∧ c r=b <;> simp only [hc,ite_true,ite_false,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_zero]
  change (∑ c : BalancedDesign.Cells m, ∑ _j : Fin rep, if c l=a ∧ c r=b then (1 : ℝ) else 0)=_
  rw [show (∑ c : BalancedDesign.Cells m, ∑ _j : Fin rep, if c l=a ∧ c r=b then (1 : ℝ) else 0)=
      (rep : ℝ)*∑ c : BalancedDesign.Cells m, if c l=a ∧ c r=b then (1 : ℝ) else 0 from by simp only [hi,Finset.mul_sum]]
  rw [product_pair_ratio (fun l ↦ Fin (m l)) l r hlr (by simpa using hm l) (by simpa using hm r)]
  letI : Nonempty (BalancedDesign.Cells m) := ⟨fun l ↦ ⟨0,hm l⟩⟩
  have hn : (Fintype.card (BalancedDesign.Cells m) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hk : (rep : ℝ)≠0 := by exact_mod_cast hrep.ne'
  have hl : (m l : ℝ)≠0 := by exact_mod_cast (hm l).ne'
  have hr : (m r : ℝ)≠0 := by exact_mod_cast (hm r).ne'
  simp only [groupSize,Obs,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp

end BalancedCrossedCounts
end ResidualProcesses

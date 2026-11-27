import EPGaussianPrefix
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Fin.Tuple.Sort
open Matrix Finset
namespace EP
namespace OrderedWeights
open GaussianPrefix

/-- Abel summation for any sorted smoothing or indicator weights, including all ties. -/
theorem weighted_le (x w : ℕ → ℝ) (n : ℕ) (M : ℝ) (hM : 0≤M)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (mono : Antitone w)
    (pref : ∀ k ≤ n, |∑ j ∈ range k, x j| ≤ M) :
    |∑ i ∈ range n, w i*x i| ≤ M := by
  cases n with
  | zero => simpa using hM
  | succ n =>
    have e := sum_range_by_parts w x (n+1)
    simp only [smul_eq_mul,Nat.add_sub_cancel] at e
    rw [e]
    have first : |w n * ∑ i ∈ range (n+1), x i| ≤ w n*M := by
      rw [abs_mul,abs_of_nonneg (hw n).1]
      apply mul_le_mul_of_nonneg_left _ (hw n).1
      exact pref (n+1) le_rfl
    have dif i : 0 ≤ w i-w (i+1) := sub_nonneg.mpr (mono (Nat.le_succ _))
    have term i (hi : i<n) : |(w (i+1)-w i)*(∑ j ∈ range (i+1), x j)| ≤ (w i-w (i+1))*M := by
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (mono (Nat.le_succ _))),neg_sub]
      apply mul_le_mul_of_nonneg_left _ (dif i)
      exact pref (i+1) (by omega)
    have total := (abs_sum_le_sum_abs _ (range n)).trans (sum_le_sum fun i hi ↦ term i (mem_range.mp hi))
    rw [← sum_mul, sum_range_sub'] at total
    linarith [abs_sub (w n*(∑ i ∈ range (n+1), x i)) (∑ i ∈ range n,
      (w (i+1)-w i)*(∑ j ∈ range (i+1), x j)),mul_le_mul_of_nonneg_right (hw 0).2 hM]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def extend {n : ℕ} (order : Fin n ≃ ι) (x : ι → ℝ) (i : ℕ) : ℝ :=
  if hi : i<n then x (order ⟨i,hi⟩) else 0

theorem prefix_range {n : ℕ} (order : Fin n ≃ ι) (x : ι → ℝ) (k : ℕ) (hk : k≤n) :
    (∑ j ∈ range k, extend order x j) = prefixSum order k x := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    have hkn : k<n := by omega
    rw [sum_range_succ,ih (by omega),extend,dite_eq_left hkn]
    unfold prefixSum
    let j : ι := order ⟨k,hkn⟩
    rw [← show (∑ i : ι, if i=j then x i else 0) = x (order ⟨k,hkn⟩) by simp [j],
      ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    have he : (order.symm i).val = k ↔ i=j := by
      change _ ↔ i=order ⟨k,hkn⟩
      rw [← order.symm_apply_eq]; exact ⟨fun h ↦ Fin.ext h,fun h ↦ congrArg Fin.val h⟩
    by_cases h : (order.symm i).val<k
    · simp [h,show (order.symm i).val<k+1 by omega,show i≠j from fun e ↦ h.ne (he.mpr e)]
    · by_cases e : i=j
      · simp [e,j]
      · have h' := he.not.mpr e; simp [h,e,show ¬(order.symm i).val<k+1 by omega]

theorem dominated {n : ℕ} (order : Fin n ≃ ι) (s x : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hm : Antitone (s ∘ order)) :
    |s ⬝ᵥ x| ≤ univ.sup' univ_nonempty (fun k : Fin (n+1) ↦ |prefixSum order k x|) := by
  let M := univ.sup' univ_nonempty (fun k : Fin (n+1) ↦ |prefixSum order k x|)
  have pref k (hk : k ≤ n) : |∑ j ∈ range k, extend order x j| ≤ M := by
    rw [prefix_range order x k hk]
    exact le_sup' (fun l : Fin (n+1) ↦ |prefixSum order l x|) (mem_univ ⟨k,by omega⟩)
  have hb i : 0 ≤ extend order s i ∧ extend order s i ≤ 1 := by
    unfold extend; split <;> simp [hs]
  have hn : Antitone (extend order s) := by
    intro i j hij
    by_cases hj : j<n
    · have hi : i<n := by omega
      simp only [extend,dite_eq_left hi,dite_eq_left hj]
      exact hm (show (⟨i,hi⟩ : Fin n)≤⟨j,hj⟩ from hij)
    · simpa [extend,hj] using (hb i).1
  have total := prefix_range order (fun i ↦ s i*x i) n le_rfl
  have eq : (∑ i ∈ range n, extend order s i*extend order x i) = s ⬝ᵥ x := by
    calc _ = ∑ i ∈ range n, extend order (fun j ↦ s j*x j) i := by
            apply sum_congr rfl; intro i hi; simp [extend,mem_range.mp hi]
         _ = _ := by rw [total]; simp [prefixSum,dotProduct]
  rw [← eq]
  exact weighted_le _ _ _ M ((abs_nonneg _).trans (pref 0 (Nat.zero_le _))) hb hn pref

omit [DecidableEq ι] in
/-- Ties in the ordering may be resolved by any sorting permutation. -/
theorem sorted (u : ι → ℝ) : ∃ order : Fin (Fintype.card ι) ≃ ι, Monotone (u ∘ order) := by
  classical
  let e := (Fintype.equivFin ι).symm
  exact ⟨(Tuple.sort (u ∘ e)).trans e,Tuple.monotone_sort (u ∘ e)⟩
end OrderedWeights
end EP

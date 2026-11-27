import ResidualProcesses.BalancedCrossedFixedSpectrum
import ResidualProcesses.ThreeProfileDesign

/-! Original repeated profiles and group-slope design columns on the native
complete-cross observation index. Weighted Gram identities are derived from
the actual rows, rather than imposed as abstract orthogonality premises. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace RepeatedProfileDesign

open BalancedCrossedCounts BalancedCrossedSpectrum BalancedIncidenceProjection

def profile (s : ℕ) (i : Fin (3*s)) : ℝ :=
  ThreeProfileDesign.profile ((finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm i).1

theorem sum_profile (s : ℕ) : (∑ i, profile s i)=0 := by
  rw [Fintype.sum_equiv (finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm
    (profile s) (fun p ↦ ThreeProfileDesign.profile p.1) (fun _ ↦ rfl),Fintype.sum_prod_type]
  simp [ThreeProfileDesign.profile,Fin.sum_univ_succ]
  <;> ring

theorem sum_profile_sq (s : ℕ) : (∑ i, (profile s i)^2)=2*(s : ℝ) := by
  rw [Fintype.sum_equiv (finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm
    (fun i ↦ (profile s i)^2) (fun p ↦ (ThreeProfileDesign.profile p.1)^2) (fun _ ↦ rfl),Fintype.sum_prod_type]
  simp [ThreeProfileDesign.profile,Fin.sum_univ_succ]
  <;> ring

theorem sum_quadratic (s : ℕ) : (∑ i, (3*(profile s i)^2-2))=0 := by
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,sum_profile_sq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem profile_quadratic_orthogonal (s : ℕ) :
    (∑ i, profile s i*(3*(profile s i)^2-2))=0 := by
  rw [Fintype.sum_equiv (finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm
    (fun i ↦ profile s i*(3*(profile s i)^2-2))
    (fun p ↦ ThreeProfileDesign.profile p.1*(3*(ThreeProfileDesign.profile p.1)^2-2))
    (fun _ ↦ rfl),Fintype.sum_prod_type]
  simp [ThreeProfileDesign.profile,Fin.sum_univ_succ]
  <;> ring

theorem quadratic_energy (s : ℕ) :
    (∑ i, (3*(profile s i)^2-2)^2)=6*(s : ℝ) := by
  rw [Fintype.sum_equiv (finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm
    (fun i ↦ (3*(profile s i)^2-2)^2)
    (fun p ↦ (3*(ThreeProfileDesign.profile p.1)^2-2)^2)
    (fun _ ↦ rfl),Fintype.sum_prod_type]
  simp [ThreeProfileDesign.profile,Fin.sum_univ_succ]
  <;> ring

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def within (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) : Matrix (Obs m rep) Unit ℝ :=
  fun i _ ↦ x i.2

noncomputable def groupSlope (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) :
    Matrix (Obs m rep) (Fin (m l)) ℝ := fun i a ↦ if i.1 l=a then x i.2 else 0

/-- Every fixed within-cell profile of mean zero is orthogonal to every
actual random-intercept incidence column. -/
theorem intercept_within (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ)
    (hx : ∑ j, x j=0) (l : L) :
    (incidence (groups m rep) l).transpose*within m rep x=0 := by
  ext a u
  change (∑ i : Obs m rep, (if i.1 l=a then (1 : ℝ) else 0)*x i.2)=0
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro c hc
  by_cases ha : c l=a <;> simp [ha,hx]

/-- All intercept levels are orthogonal to the actual omitted group-slope
columns, including their own level. -/
theorem intercept_slope (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ)
    (hx : ∑ j, x j=0) (l r : L) :
    (incidence (groups m rep) r).transpose*groupSlope m rep x l=0 := by
  ext a b
  change (∑ i : Obs m rep, (if i.1 r=a then (1 : ℝ) else 0)*(if i.1 l=b then x i.2 else 0))=0
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro c hc
  by_cases h : c l=b <;> simp [h,← Finset.mul_sum,hx]

/-- The group-slope Gram matrix has its exact original observation scale. -/
theorem slope_gram (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (x : Fin rep → ℝ) (l : L) :
    (groupSlope m rep x l).transpose*groupSlope m rep x l=
      (((Fintype.card (BalancedDesign.Cells m) : ℝ)/(m l : ℝ))*(∑ j, (x j)^2)) • 1 := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,groupSlope,Fintype.sum_prod_type,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hab : a=b
  · subst b
    have he (c : BalancedDesign.Cells m) : (∑ j : Fin rep, (if c l=a then x j else 0)*(if c l=a then x j else 0))=
        (if c l=a then (1 : ℝ) else 0)*(∑ j, (x j)^2) := by
      by_cases hc : c l=a <;> simp [hc,pow_two]
    simp only [he,← Finset.sum_mul]
    rw [product_fiber_ratio (fun l ↦ Fin (m l)) l (by simpa using hm l) a]
    simp
  · have he (c : BalancedDesign.Cells m) (j : Fin rep) : (if c l=a then x j else 0)*(if c l=b then x j else 0)=0 := by
      by_cases ha : c l=a <;> by_cases hb : c l=b <;> simp_all
    simp only [he,Finset.sum_const_zero,hab,ite_false,mul_zero]

/-- Summing group-slope columns gives the original fixed slope. -/
theorem slope_spans_within (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) :
    groupSlope m rep x l*(BalancedFixedSpace.intercept : Matrix (Fin (m l)) Unit ℝ)=within m rep x := by
  ext i u
  simp [Matrix.mul_apply,groupSlope,within,BalancedFixedSpace.intercept]

end RepeatedProfileDesign
end ResidualProcesses

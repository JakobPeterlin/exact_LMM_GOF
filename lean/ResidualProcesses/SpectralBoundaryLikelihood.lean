import ResidualProcesses.DiagonalLikelihood
import ResidualProcesses.BoundaryLikelihood

/-! Balanced-boundary likelihood formulas in complete eigenspace coordinates.
The original-observation balanced-design eigenspace construction is separate;
no determinant or profiled/restricted objective decomposition is assumed here. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace SpectralBoundaryLikelihood

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def constantEigenvalue (t : ℝ) (lam : L → ℝ) := t+∑ l, (lam l-t)

noncomputable def covariance (d : L → ℕ) (p r : ℕ) (t : ℝ) (lam : L → ℝ) :=
  DiagonalLikelihood.covariance
    (Sum.elim (fun _ : Unit ↦ constantEigenvalue t lam) (fun _ : Fin p ↦ t))
    (Sum.elim (fun a : (l : L) × Fin (d l) ↦ lam a.1) (fun _ : Fin r ↦ t))

abbrev ResidualIndex (d : L → ℕ) (r : ℕ) := ((l : L) × Fin (d l)) ⊕ Fin r
abbrev Index (d : L → ℕ) (p r : ℕ) := (Unit ⊕ Fin p) ⊕ ResidualIndex d r

noncomputable def factorEnergy {d : L → ℕ} {p r : ℕ} (y : Index d p r → ℝ) (l : L) :=
  ∑ k, (y (Sum.inr (Sum.inl ⟨l,k⟩)))^2
noncomputable def residualEnergy {d : L → ℕ} {p r : ℕ} (y : Index d p r → ℝ) :=
  ∑ k, (y (Sum.inr (Sum.inr k)))^2

/-- The constant-space eigenvalue stays positive even with zero components. -/
theorem constant_positive (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) :
    0 < constantEigenvalue t lam := by
  exact add_pos_of_pos_of_nonneg ht (Finset.sum_nonneg (fun l _ ↦ sub_nonneg.mpr (hlam l)))

/-- The ML constant-space log determinant and fitted within-space degrees
are explicitly retained in the actual matrix-profiled objective. -/
theorem ml_objective (d : L → ℕ) (p r : ℕ) (t : ℝ) (lam : L → ℝ)
    (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Index d p r → ℝ) :
    ProjectedLikelihood.profiledObjective DiagonalLikelihood.fixedDesign (covariance d p r t lam) y=
      Real.log (constantEigenvalue t lam)+((p+r : ℕ) : ℝ)*Real.log t+residualEnergy y/t+
      ∑ l, BoundaryLikelihood.loss (d l) (factorEnergy y l) (lam l) := by
  rw [covariance,DiagonalLikelihood.profiled_objective]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma,
      Fintype.card_unique,Nat.cast_one,one_mul,Finset.sum_add_distrib,Finset.sum_const,Fintype.card_fin,Finset.card_univ,
      nsmul_eq_mul,← Finset.sum_div,BoundaryLikelihood.loss,factorEnergy,residualEnergy,Nat.cast_add]
    ring
  · intro i
    cases i
    · exact constant_positive t lam ht hlam
    · exact ht
  · intro i
    cases i with
    | inl a => exact ht.trans_le (hlam a.1)
    | inr a => exact ht

/-- The actual complete-contrast REML objective deletes precisely the fitted
coordinates, including the constant eigendirection. -/
theorem reml_objective (d : L → ℕ) (p r : ℕ) (t : ℝ) (lam : L → ℝ)
    (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Index d p r → ℝ) :
    REMLProjected.contrastObjective DiagonalLikelihood.contrasts (covariance d p r t lam) y=
      (r : ℝ)*Real.log t+residualEnergy y/t+
      ∑ l, BoundaryLikelihood.loss (d l) (factorEnergy y l) (lam l) := by
  rw [covariance,DiagonalLikelihood.restricted_objective]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma,
      Finset.sum_add_distrib,Finset.sum_const,Fintype.card_fin,Finset.card_univ,
      nsmul_eq_mul,← Finset.sum_div,BoundaryLikelihood.loss,factorEnergy,residualEnergy]
    ring
  · intro i
    cases i with
    | inl a => exact ht.trans_le (hlam a.1)
    | inr a => exact ht

/-- Updating a single covariance eigenvalue leaves every other coordinate
term unchanged, with the exact dependence made explicit. -/
theorem sum_update (f : L → ℝ → ℝ) (lam : L → ℝ) (l : L) (z : ℝ) :
    (∑ j, f j (Function.update lam l z j))=
      f l z+∑ j ∈ Finset.univ.erase l, f j (lam j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem constant_update (t : ℝ) (lam : L → ℝ) (l : L) (z : ℝ) :
    constantEigenvalue t (Function.update lam l z)=
      z+∑ j ∈ Finset.univ.erase l, (lam j-t) := by
  rw [constantEigenvalue,sum_update (fun _ x ↦ x-t)]
  ring

/-- The coordinate loss follows from the actual profiled covariance objective,
including its coupling through the constant eigenvalue. -/
theorem ml_coordinate_objective (d : L → ℕ) (p r : ℕ) (t : ℝ) (lam : L → ℝ)
    (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Index d p r → ℝ)
    (l : L) (z : ℝ) (hz : t ≤ z) :
    ProjectedLikelihood.profiledObjective DiagonalLikelihood.fixedDesign
      (covariance d p r t (Function.update lam l z)) y=
      (((p+r : ℕ) : ℝ)*Real.log t+residualEnergy y/t+
        ∑ j ∈ Finset.univ.erase l, BoundaryLikelihood.loss (d j) (factorEnergy y j) (lam j))+
      (BoundaryLikelihood.loss (d l) (factorEnergy y l) z+
        Real.log (z+∑ j ∈ Finset.univ.erase l, (lam j-t))) := by
  have hnew : ∀ j, t ≤ Function.update lam l z j := by
    intro j
    by_cases h : j=l
    · simp [h,hz]
    · simpa [Function.update_of_ne h] using hlam j
  rw [ml_objective d p r t _ ht hnew,constant_update,sum_update]
  ring

/-- Every global profiled ML fit, in the displayed complete eigenspace model,
obeys the clipped eigenvalue bounds; coordinate stationarity is derived. -/
theorem ml_global_bounds (d : L → ℕ) (hd : ∀ l, 0 < d l) (p r : ℕ)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l)
    (y : Index d p r → ℝ)
    (hfit : ∀ lam', (∀ j, t ≤ lam' j) →
      ProjectedLikelihood.profiledObjective DiagonalLikelihood.fixedDesign (covariance d p r t lam) y ≤
      ProjectedLikelihood.profiledObjective DiagonalLikelihood.fixedDesign (covariance d p r t lam') y)
    (l : L) :
    max t (factorEnergy y l/((d l : ℝ)+1)) ≤ lam l ∧
      lam l ≤ max t (factorEnergy y l/(d l : ℝ)) := by
  let c := ∑ j ∈ Finset.univ.erase l, (lam j-t)
  have hc : 0 ≤ c := Finset.sum_nonneg (fun j _ ↦ sub_nonneg.mpr (hlam j))
  apply BoundaryLikelihood.coordinate_clipped_bounds (d l) (factorEnergy y l) c t (lam l)
    (by exact_mod_cast hd l) ht (hlam l) hc
  intro z hz
  have hnew : ∀ j, t ≤ Function.update lam l z j := by
    intro j
    by_cases h : j=l
    · simp [h,hz]
    · simpa [Function.update_of_ne h] using hlam j
  have hh := hfit (Function.update lam l z) hnew
  have he := ml_coordinate_objective d p r t lam ht hlam y l (lam l) (hlam l)
  simp only [Function.update_eq_self] at he
  rw [he,ml_coordinate_objective d p r t lam ht hlam y l z hz] at hh
  exact (add_le_add_iff_left _).mp hh

/-- Complete-contrast REML separates each factor eigenvalue exactly. -/
theorem reml_coordinate_objective (d : L → ℕ) (p r : ℕ) (t : ℝ) (lam : L → ℝ)
    (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Index d p r → ℝ)
    (l : L) (z : ℝ) (hz : t ≤ z) :
    REMLProjected.contrastObjective DiagonalLikelihood.contrasts
      (covariance d p r t (Function.update lam l z)) y=
      ((r : ℝ)*Real.log t+residualEnergy y/t+
        ∑ j ∈ Finset.univ.erase l, BoundaryLikelihood.loss (d j) (factorEnergy y j) (lam j))+
      BoundaryLikelihood.loss (d l) (factorEnergy y l) z := by
  have hnew : ∀ j, t ≤ Function.update lam l z j := by
    intro j
    by_cases h : j=l
    · simp [h,hz]
    · simpa [Function.update_of_ne h] using hlam j
  rw [reml_objective d p r t _ ht hnew,sum_update]
  ring

/-- Every global complete-contrast REML fit has the displayed clipped
factor eigenvalue, including fitted zero variance components. -/
theorem reml_global_coordinate (d : L → ℕ) (hd : ∀ l, 0 < d l) (p r : ℕ)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l)
    (y : Index d p r → ℝ)
    (hfit : ∀ lam', (∀ j, t ≤ lam' j) →
      REMLProjected.contrastObjective DiagonalLikelihood.contrasts (covariance d p r t lam) y ≤
      REMLProjected.contrastObjective DiagonalLikelihood.contrasts (covariance d p r t lam') y)
    (l : L) : lam l=max t (factorEnergy y l/(d l : ℝ)) := by
  apply BoundaryLikelihood.reml_coordinate (d l) (factorEnergy y l) t (lam l)
    (by exact_mod_cast hd l) ht (hlam l)
  intro z hz
  have hnew : ∀ j, t ≤ Function.update lam l z j := by
    intro j
    by_cases h : j=l
    · simp [h,hz]
    · simpa [Function.update_of_ne h] using hlam j
  have hh := hfit (Function.update lam l z) hnew
  have he := reml_coordinate_objective d p r t lam ht hlam y l (lam l) (hlam l)
  simp only [Function.update_eq_self] at he
  rw [he,reml_coordinate_objective d p r t lam ht hlam y l z hz] at hh
  exact (add_le_add_iff_left _).mp hh

end SpectralBoundaryLikelihood
end ResidualProcesses

import ResidualProcesses.BalancedCrossedFixedSpectrum
import ResidualProcesses.PartitionedSpectralLikelihood
import ResidualProcesses.SpectralBoundaryLikelihood

/-! The actual original-observation ML and complete-contrast REML likelihoods
for balanced crossed intercepts, including zero variance components. The
variance/eigenvalue parametrisation is explicitly invertible, and all fixed
and residual coordinates come from the original design. -/

open Matrix Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ResidualProcesses
namespace BalancedCrossedLikelihood

open BalancedCrossedCounts BalancedCrossedFixedSpectrum

variable {L F : Type*} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

noncomputable def variances (m : L → ℕ) (rep : ℕ) (t : ℝ) (lam : L → ℝ) : L → ℝ :=
  fun l ↦ (lam l-t)/groupSize m rep l
noncomputable def covariance (m : L → ℕ) (rep : ℕ) (t : ℝ) (lam : L → ℝ) :
    Matrix (Obs m rep) (Obs m rep) ℝ :=
  BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups m rep) t (variances m rep t lam)
noncomputable def blockValues (t : ℝ) (lam : L → ℝ) : Block L → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ SpectralBoundaryLikelihood.constantEigenvalue t lam) (fun _ ↦ t))
    (Sum.elim lam (fun _ ↦ t))
noncomputable def errorDegrees (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ) :=
  OrthogonalBlockBasis.dimension (blocks m rep X (Sum.inr (Sum.inr ())))
noncomputable def factorEnergy (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ)
    (y : Obs m rep → ℝ) (l : L) : ℝ :=
  ∑ a, (((OrthogonalBlockBasis.basis (blocks m rep X (Sum.inr (Sum.inl l)))).transpose *ᵥ y) a)^2
noncomputable def errorEnergy (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ)
    (y : Obs m rep → ℝ) : ℝ :=
  ∑ a, (((OrthogonalBlockBasis.basis (blocks m rep X (Sum.inr (Sum.inr ())))).transpose *ᵥ y) a)^2
noncomputable def contrasts (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ) :=
  PartitionedSpectralLikelihood.errors (blocks m rep X)

/-- Feasible eigenvalues correspond to actual nonnegative variance components. -/
theorem variances_nonnegative (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (t : ℝ) (lam : L → ℝ) (hlam : ∀ l, t ≤ lam l) (l : L) : 0 ≤ variances m rep t lam l :=
  div_nonneg (sub_nonneg.mpr (hlam l)) (group_size_positive m hm rep hrep l).le

/-- Reparametrising the original variance components does not change any
observation-covariance matrix, including at zero components. -/
theorem original_covariance (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (t : ℝ) (u : L → ℝ) :
    covariance m rep t (fun l ↦ t+groupSize m rep l*u l)=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups m rep) t u := by
  have he : variances m rep t (fun l ↦ t+groupSize m rep l*u l)=u := by
    funext l
    dsimp only [variances]
    have hk := (group_size_positive m hm rep hrep l).ne'
    field_simp
    ring
  rw [covariance,he]

/-- Original covariance actions in the actual fitted/error blocks, expressed
in the equivalent constrained eigenvalue parametrisation. -/
theorem covariance_actions (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (t : ℝ) (lam : L → ℝ) (j : Block L) :
    covariance m rep t lam*blocks m rep X j=blockValues t lam j • blocks m rep X j := by
  have he l : groupSize m rep l*variances m rep t lam l=lam l-t := by
    dsimp only [variances]
    exact mul_div_cancel₀ _ (group_size_positive m hm rep hrep l).ne'
  have hh := BalancedCrossedFixedSpectrum.covariance_actions m hm rep hrep l₀ X hX t (variances m rep t lam) j
  have hv : eigenvalues m rep t (variances m rep t lam)=blockValues t lam := by
    funext j
    rcases j with (⟨⟩ | ⟨⟩) | (j | ⟨⟩)
    · simp only [eigenvalues,blockValues,Sum.elim_inl,he,SpectralBoundaryLikelihood.constantEigenvalue]
    · rfl
    · simp only [eigenvalues,blockValues,Sum.elim_inr,Sum.elim_inl,he,add_sub_cancel]
    · rfl
  simpa only [hv,covariance] using hh

theorem blockValues_positive (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l)
    (j : Block L) : 0 < blockValues t lam j := by
  rcases j with (⟨⟩ | ⟨⟩) | (j | ⟨⟩)
  · exact SpectralBoundaryLikelihood.constant_positive t lam ht hlam
  · exact ht
  · exact ht.trans_le (hlam j)
  · exact ht

/-- Constructed REML contrasts are orthonormal and span the residual space
of the actual original fixed design [1,X_W]. -/
theorem actual_contrasts (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0) :
    (contrasts m rep X).transpose*contrasts m rep X=1 ∧
      contrasts m rep X*(contrasts m rep X).transpose=GeneralProjection.residualMatrix (BalancedFixedSpace.design X) := by
  obtain ⟨hs,hi,ho,hc⟩ := block_properties m hm rep hrep l₀ X hX
  exact PartitionedSpectralLikelihood.actual_contrasts _ hs hi ho hc _
    (actual_fitted_projection m hm rep hrep l₀ X hX)

/-- The original profiled ML objective, including its coupled constant-space
term and every fitted within-direction log determinant. -/
theorem ml_objective (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Obs m rep → ℝ) :
    ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X) (covariance m rep t lam) y=
      Real.log (SpectralBoundaryLikelihood.constantEigenvalue t lam)+
        ((Fintype.card F+errorDegrees m rep X : ℕ) : ℝ)*Real.log t+errorEnergy m rep X y/t+
        ∑ l, BoundaryLikelihood.loss ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l) (lam l) := by
  obtain ⟨hs,hi,ho,hc⟩ := block_properties m hm rep hrep l₀ X hX
  have hh := PartitionedSpectralLikelihood.actual_ml _ hs hi ho hc _ hXi
    (actual_fitted_projection m hm rep hrep l₀ X hX) _ _ (blockValues_positive t lam ht hlam)
    (covariance_actions m hm rep hrep l₀ X hX t lam) y
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,blockValues,Sum.elim_inl,Sum.elim_inr,
    constant_dimension m hm rep hrep X,within_dimension m rep X hXi,
    factor_dimension m hm rep hrep X,Nat.cast_one,one_mul] at hh
  rw [hh]
  simp only [BoundaryLikelihood.loss,factorEnergy,errorEnergy,errorDegrees,Nat.cast_add]
  ring

/-- The original complete-contrast REML objective removes the fitted
constant and within-direction terms and keeps exactly the error degrees. -/
theorem reml_objective (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Obs m rep → ℝ) :
    REMLProjected.contrastObjective (contrasts m rep X) (covariance m rep t lam) y=
      (errorDegrees m rep X : ℝ)*Real.log t+errorEnergy m rep X y/t+
        ∑ l, BoundaryLikelihood.loss ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l) (lam l) := by
  obtain ⟨hs,hi,ho,hc⟩ := block_properties m hm rep hrep l₀ X hX
  have hh := PartitionedSpectralLikelihood.actual_reml _ hs hi ho hc _ _ (blockValues_positive t lam ht hlam)
    (covariance_actions m hm rep hrep l₀ X hX t lam) y
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,blockValues,Sum.elim_inl,Sum.elim_inr,
    factor_dimension m hm rep hrep X] at hh
  rw [contrasts,hh]
  simp only [BoundaryLikelihood.loss,factorEnergy,errorEnergy,errorDegrees]
  ring


/-- A global original ML fit yields the actual single-coordinate comparison,
with its constant-space coupling retained. No scalar optimality is assumed. -/
theorem ml_coordinate_comparison (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Obs m rep → ℝ)
    (hfit : ∀ lam', (∀ j, t ≤ lam' j) →
      ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X) (covariance m rep t lam) y ≤
      ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X) (covariance m rep t lam') y)
    (l : L) (z : ℝ) (hz : t ≤ z) :
    BoundaryLikelihood.loss ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l) (lam l)+
      Real.log (lam l+∑ j ∈ Finset.univ.erase l, (lam j-t)) ≤
    BoundaryLikelihood.loss ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l) z+
      Real.log (z+∑ j ∈ Finset.univ.erase l, (lam j-t)) := by
  have hnew : ∀ j, t ≤ Function.update lam l z j := by
    intro j
    by_cases h : j=l
    · simp [h,hz]
    · simpa [Function.update_of_ne h] using hlam j
  have hh := hfit (Function.update lam l z) hnew
  rw [ml_objective m hm rep hrep l₀ X hX hXi t lam ht hlam y,
    ml_objective m hm rep hrep l₀ X hX hXi t _ ht hnew y,
    SpectralBoundaryLikelihood.constant_update,SpectralBoundaryLikelihood.sum_update] at hh
  have he := SpectralBoundaryLikelihood.constant_update t lam l (lam l)
  simp only [Function.update_eq_self] at he
  rw [he,← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hh
  linarith

/-- Every original profiled ML fit satisfies the finite clipped bounds. -/
theorem ml_coordinate_bounds (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Obs m rep → ℝ)
    (hfit : ∀ lam', (∀ j, t ≤ lam' j) →
      ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X) (covariance m rep t lam) y ≤
      ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X) (covariance m rep t lam') y)
    (l : L) (hd : 1 < m l) :
    max t (factorEnergy m rep X y l/(((m l-1 : ℕ) : ℝ)+1)) ≤ lam l ∧
      lam l ≤ max t (factorEnergy m rep X y l/((m l-1 : ℕ) : ℝ)) := by
  apply BoundaryLikelihood.coordinate_clipped_bounds ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l)
    (∑ j ∈ Finset.univ.erase l, (lam j-t)) t (lam l)
    (by exact_mod_cast Nat.sub_pos_of_lt hd) ht (hlam l)
    (Finset.sum_nonneg (fun j _ ↦ sub_nonneg.mpr (hlam j)))
  exact ml_coordinate_comparison m hm rep hrep l₀ X hX hXi t lam ht hlam y hfit l

/-- A global original complete-contrast REML fit supplies each scalar
factor comparison directly, without a postulated score equation. -/
theorem reml_coordinate_comparison (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Obs m rep → ℝ)
    (hfit : ∀ lam', (∀ j, t ≤ lam' j) →
      REMLProjected.contrastObjective (contrasts m rep X) (covariance m rep t lam) y ≤
      REMLProjected.contrastObjective (contrasts m rep X) (covariance m rep t lam') y)
    (l : L) (z : ℝ) (hz : t ≤ z) :
    BoundaryLikelihood.loss ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l) (lam l) ≤
      BoundaryLikelihood.loss ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l) z := by
  have hnew : ∀ j, t ≤ Function.update lam l z j := by
    intro j
    by_cases h : j=l
    · simp [h,hz]
    · simpa [Function.update_of_ne h] using hlam j
  have hh := hfit (Function.update lam l z) hnew
  rw [reml_objective m hm rep hrep l₀ X hX t lam ht hlam y,
    reml_objective m hm rep hrep l₀ X hX t _ ht hnew y,
    SpectralBoundaryLikelihood.sum_update,← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hh
  linarith

/-- Every original complete-contrast REML fit has the exact clipped factor
coordinate, including fitted zero variance components. -/
theorem reml_coordinate_value (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Obs m rep → ℝ)
    (hfit : ∀ lam', (∀ j, t ≤ lam' j) →
      REMLProjected.contrastObjective (contrasts m rep X) (covariance m rep t lam) y ≤
      REMLProjected.contrastObjective (contrasts m rep X) (covariance m rep t lam') y)
    (l : L) (hd : 1 < m l) :
    lam l=max t (factorEnergy m rep X y l/((m l-1 : ℕ) : ℝ)) := by
  apply BoundaryLikelihood.reml_coordinate ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l) t (lam l)
    (by exact_mod_cast Nat.sub_pos_of_lt hd) ht (hlam l)
  exact reml_coordinate_comparison m hm rep hrep l₀ X hX t lam ht hlam y hfit l

end BalancedCrossedLikelihood
end ResidualProcesses

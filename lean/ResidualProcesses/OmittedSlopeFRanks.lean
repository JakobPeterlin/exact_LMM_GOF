import ResidualProcesses.OmittedSlopeFWeights
import ResidualProcesses.ScalarGridRanks

/-! Actual fitted-grid F statistics reduce to one absolute scalar contrast,
with a common fit across the primary and Gaussian reference array. -/
open Matrix Finset
open scoped MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ResidualProcesses
namespace OmittedSlopeFRanks
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeContrast OmittedSlopeFMatrix
open OmittedSlopeFWeights ScalarGridRanks DataDrivenRanks FiniteRankCalibration
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def gridProcess (m : L → ℕ) (s : ℕ) (t : ℝ) (lam : L → ℝ)
    (useIndicator : Bool) (scale alpha beta : ℝ) (y : Obs m (3*s) → ℝ) :
    Fin (Fintype.card (Obs m (3*s))) → ℝ := fun i ↦
  (Real.sqrt (Fintype.card (Obs m (3*s)) : ℝ))⁻¹*
    ((weights m s (fun x ↦ weight useIndicator scale
      (alpha+beta*x-(alpha+beta*profile s ((Fintype.equivFin (Obs m (3*s))).symm i).2)))).transpose *ᵥ
        (primary m s t lam *ᵥ y)) ()

/-- Exact finite-grid factorization of the actual principal-root process. -/
theorem grid_factorization (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r)
    (useIndicator : Bool) (scale alpha beta : ℝ) (y : Obs m (3*s) → ℝ) :
    gridProcess m s t lam useIndicator scale alpha beta y=
      (((quadratic m s).transpose *ᵥ y) ()/Real.sqrt t) •
        ((Real.sqrt (Fintype.card (Obs m (3*s)) : ℝ))⁻¹ •
          gridCoefficient m s useIndicator scale beta) := by
  funext i
  simp only [gridProcess,Matrix.mulVec_mulVec,
    primary_weight_row m hm s hs l t ht lam hlam,
    fitted_threshold_coefficient,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  ring

/-- The exact contrast rank is unchanged by its deterministic positive
normalization, including ties. -/
theorem normalizing_rank {R : Type*} [Fintype R] (z : R → ℝ) (c : ℝ) (hc : 0 < c) (b : R) :
    rank (fun i ↦ -|z i/c|) b=rank (fun i ↦ -|z i|) b := by
  unfold DataDrivenRanks.rank
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,neg_le_neg_iff,abs_div,abs_of_pos hc,
    div_le_div_iff_of_pos_right hc]

/-- Complete pointwise rank identity for actual KS/root-CvM F grids,
including symmetric selection among fixed, relative and indicator scales.
Every array row uses the same fitted covariance and fitted ordering. -/
theorem scalar_rank {Rows J : Type*} [Fintype Rows] [Fintype J] [Nonempty J]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r)
    (useCvM : Bool) (useIndicator : J → Bool) (scale : J → ℝ) (hscale : ∀ j, 0 < scale j)
    (alpha beta : ℝ) (hbeta : beta≠0) (y : Rows → Obs m (3*s) → ℝ) (b : Rows) :
    rank (scaleScore (fun b j ↦ FiniteGridStatistics.gridStatistic useCvM
      (gridProcess m s t lam (useIndicator j) (scale j) alpha beta (y b)))) b=
      rank (fun b ↦ -|((quadratic m s).transpose *ᵥ y b) ()/
        (Real.sqrt t*Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))|) b := by
  haveI : Nonempty (Obs m (3*s)) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,by omega⟩)⟩
  have hN : 0 < Fintype.card (Obs m (3*s)) := Fintype.card_pos
  have hsN : Real.sqrt (Fintype.card (Obs m (3*s)) : ℝ)≠0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
  have hq j : ∃ i, ((Real.sqrt (Fintype.card (Obs m (3*s)) : ℝ))⁻¹ •
      gridCoefficient m s (useIndicator j) (scale j) beta) i≠0 := by
    obtain ⟨i,hi⟩ := grid_nonzero m hm s hs (useIndicator j) (scale j) beta (hscale j) hbeta
    refine ⟨i,?_⟩
    exact mul_ne_zero (inv_ne_zero hsN) hi
  simp only [grid_factorization m hm s hs l t ht lam hlam]
  rw [grid_scale_rank hN useCvM _ hq]
  have hnorm := normalizing_rank (fun b ↦ ((quadratic m s).transpose *ᵥ y b) ()/Real.sqrt t)
    (Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (by exact_mod_cast hN))) b
  simpa only [div_div] using hnorm.symm

/-- The same rank identity's Gaussian reference scalar is exactly the
normalised raw standard-Gaussian contrast, with fitted covariance cancelled. -/
theorem reference_scalar (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) (ξ : Obs m (3*s) → ℝ) :
    ((quadratic m s).transpose *ᵥ (CFC.sqrt (BalancedCrossedLikelihood.covariance m (3*s) t lam) *ᵥ ξ)) ()/
      (Real.sqrt t*Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))=
        ((quadratic m s).transpose *ᵥ ξ) ()/Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)) := by
  have hr := PositiveRootActions.sqrt_action _ (working_positive m hm s hs l t ht lam hlam).posSemidef
    (quadratic m s) t ht (working_action m hm s hs l t lam)
  have htq := congrArg Matrix.transpose hr
  have hsq : (CFC.sqrt (BalancedCrossedLikelihood.covariance m (3*s) t lam)).transpose=
      CFC.sqrt (BalancedCrossedLikelihood.covariance m (3*s) t lam) := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (BalancedCrossedLikelihood.covariance m (3*s) t lam)).star_eq
  simp only [Matrix.transpose_mul,Matrix.transpose_smul,hsq] at htq
  rw [Matrix.mulVec_mulVec,htq,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr ht).ne']
end OmittedSlopeFRanks
end ResidualProcesses

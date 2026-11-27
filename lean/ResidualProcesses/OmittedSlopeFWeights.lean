import ResidualProcesses.OmittedSlopeFMatrix
import ResidualProcesses.SmoothedGridContrasts

/-! Nonzero scalar F multipliers on the actual repeated observation grid,
for both finite quintic smoothing and the closed indicator. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeFWeights
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeFMatrix SmoothedGridContrasts
open QuinticSmoothing

noncomputable def weight (useIndicator : Bool) (lam x : ℝ) : ℝ :=
  if useIndicator then indicator x else sigma lam x

/-- At the actual centre profile, a smooth F coefficient is strictly negative
for every positive finite smoothing scale and every nonzero fitted slope. -/
theorem smooth_center (lam beta : ℝ) (hlam : 0 < lam) (hbeta : beta≠0) :
    coefficient (fun x ↦ sigma lam (beta*x))<0 := by
  have hi := triple_contrast_identity lam beta 0 hlam.le (by norm_num)
  simp only [sub_zero,neg_zero] at hi
  have hl := base_lt_one (lam*|beta|) (mul_pos hlam (abs_pos.mpr hbeta))
  change sigma lam |beta|<1 at hl
  unfold coefficient
  simp only [mul_neg_one,mul_zero,mul_one]
  rw [hi]
  linarith

/-- Closed indicator ties at the centre leave a coefficient of exactly -1/6. -/
theorem indicator_center (beta : ℝ) (hbeta : beta≠0) :
    coefficient (fun x ↦ indicator (beta*x))=-(1/6 : ℝ) := by
  have hi := indicator_triple_contrast beta 0 (by norm_num) (abs_pos.mpr hbeta)
  simp only [sub_zero,neg_zero] at hi
  unfold coefficient
  simp only [mul_neg_one,mul_zero,mul_one]
  rw [hi]
  ring

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A centre profile is present in the original grid, even at s=1. -/
theorem center_present (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) :
    ∃ i : Obs m (3*s), profile s i.2=0 := by
  refine ⟨(fun r ↦ ⟨0,hm r⟩,finProdFinEquiv (⟨1,by omega⟩,⟨0,hs⟩)),?_⟩
  simp [profile,ThreeProfileDesign.profile]

noncomputable def gridCoefficient (m : L → ℕ) (s : ℕ) (useIndicator : Bool)
    (lam beta : ℝ) : Fin (Fintype.card (Obs m (3*s))) → ℝ := fun i ↦
  coefficient (fun x ↦ weight useIndicator lam
    (beta*x-beta*profile s ((Fintype.equivFin (Obs m (3*s))).symm i).2))

/-- Every retained smoothing/indicator column has a nonzero original-grid
coefficient. Relative scales only require their actual value to be positive. -/
theorem grid_nonzero (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s)
    (useIndicator : Bool) (lam beta : ℝ) (hlam : 0 < lam) (hbeta : beta≠0) :
    ∃ i, gridCoefficient m s useIndicator lam beta i≠0 := by
  obtain ⟨i,hi⟩ := center_present m hm s hs
  refine ⟨Fintype.equivFin (Obs m (3*s)) i,?_⟩
  simp only [gridCoefficient,Equiv.symm_apply_apply,hi,mul_zero,sub_zero]
  cases useIndicator
  · exact (smooth_center lam beta hlam hbeta).ne
  · change coefficient (fun x ↦ indicator (beta*x))≠0
    rw [indicator_center beta hbeta]
    norm_num

/-- An arbitrary fitted intercept cancels exactly between each fitted
ordering and its matching raw-observation threshold. -/
theorem fitted_threshold_coefficient (m : L → ℕ) (s : ℕ) (useIndicator : Bool)
    (lam alpha beta : ℝ) (i : Fin (Fintype.card (Obs m (3*s)))) :
    coefficient (fun x ↦ weight useIndicator lam
      (alpha+beta*x-(alpha+beta*profile s ((Fintype.equivFin (Obs m (3*s))).symm i).2)))=
        gridCoefficient m s useIndicator lam beta i := by
  congr 1
  funext x
  congr 1
  ring
end OmittedSlopeFWeights
end ResidualProcesses

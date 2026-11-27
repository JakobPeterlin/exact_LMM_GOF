import ResidualProcesses.BalancedCrossedLikelihood

/-! Native balanced crossed ML/REML comparison for noise consistency. The
only candidate cost is the actual true log determinant and factor energies;
no noise-estimator consistency or scalar optimization conclusion is assumed. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedCrossedNoiseComparison

open BalancedCrossedCounts BalancedCrossedLikelihood

variable {L F : Type*} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

noncomputable def objective (restricted : Bool) (m : L → ℕ) (rep : ℕ)
    (X : Matrix (Obs m rep) F ℝ) (t : ℝ) (lam : L → ℝ) (y : Obs m rep → ℝ) : ℝ :=
  if restricted then REMLProjected.contrastObjective (contrasts m rep X) (covariance m rep t lam) y
  else ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X) (covariance m rep t lam) y
noncomputable def degrees (restricted : Bool) (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ) : ℕ :=
  errorDegrees m rep X+(∑ l, (m l-1))+(if restricted then 0 else Fintype.card F+1)
noncomputable def logPenalty (restricted : Bool) (m : L → ℕ) (t : ℝ) (lam : L → ℝ) : ℝ :=
  (∑ l, ((m l-1 : ℕ) : ℝ)*Real.log (lam l/t))+
    (if restricted then 0 else Real.log (SpectralBoundaryLikelihood.constantEigenvalue t lam/t))
noncomputable def factorCost (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ)
    (lam : L → ℝ) (y : Obs m rep → ℝ) : ℝ := ∑ l, factorEnergy m rep X y l/lam l

theorem factor_energy_nonnegative (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ)
    (y : Obs m rep → ℝ) (l : L) : 0 ≤ factorEnergy m rep X y l := by
  exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Every feasible actual covariance gives the scalar noise likelihood
lower bound with the correct ML or complete-contrast REML degrees. -/
theorem noise_lower_bound (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Obs m rep → ℝ)
    (restricted : Bool) :
    (degrees restricted m rep X : ℝ)*Real.log t+errorEnergy m rep X y/t ≤
      objective restricted m rep X t lam y := by
  have hb : (∑ l, ((m l-1 : ℕ) : ℝ))*Real.log t ≤
      ∑ l, BoundaryLikelihood.loss ((m l-1 : ℕ) : ℝ) (factorEnergy m rep X y l) (lam l) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log ht (hlam l))
      (Nat.cast_nonneg (m l-1) : (0 : ℝ) ≤ (m l-1 : ℕ))
    have he := div_nonneg (factor_energy_nonnegative m rep X y l) (ht.trans_le (hlam l)).le
    dsimp only [BoundaryLikelihood.loss]
    linarith
  have hc : Real.log t ≤ Real.log (SpectralBoundaryLikelihood.constantEigenvalue t lam) := by
    apply Real.log_le_log ht
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun l _ ↦ sub_nonneg.mpr (hlam l)))
  cases restricted
  · simp only [objective,Bool.false_eq_true,ite_false]
    rw [BalancedCrossedLikelihood.ml_objective m hm rep hrep l₀ X hX hXi t lam ht hlam y]
    simp only [degrees,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
    nlinarith
  · simp only [objective,ite_true]
    rw [BalancedCrossedLikelihood.reml_objective m hm rep hrep l₀ X hX t lam ht hlam y]
    simp only [degrees,ite_true,add_zero,Nat.cast_add,Nat.cast_sum]
    nlinarith

/-- The actual candidate objective separates into the scalar noise loss,
the true relative log determinant and the actual factor-coordinate cost. -/
theorem candidate_identity (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l) (y : Obs m rep → ℝ)
    (restricted : Bool) :
    objective restricted m rep X t lam y=
      (degrees restricted m rep X : ℝ)*Real.log t+errorEnergy m rep X y/t+
        logPenalty restricted m t lam+factorCost m rep X lam y := by
  have hl l := (ht.trans_le (hlam l)).ne'
  have hc := (SpectralBoundaryLikelihood.constant_positive t lam ht hlam).ne'
  cases restricted
  · simp only [objective,Bool.false_eq_true,ite_false]
    rw [BalancedCrossedLikelihood.ml_objective m hm rep hrep l₀ X hX hXi t lam ht hlam y]
    simp only [degrees,logPenalty,factorCost,Bool.false_eq_true,ite_false,BoundaryLikelihood.loss,Real.log_div (hl _) ht.ne',
      Real.log_div hc ht.ne',mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      Nat.cast_add,Nat.cast_one,Nat.cast_sum]
    ring
  · simp only [objective,ite_true]
    rw [BalancedCrossedLikelihood.reml_objective m hm rep hrep l₀ X hX t lam ht hlam y]
    simp only [degrees,logPenalty,factorCost,ite_true,BoundaryLikelihood.loss,Real.log_div (hl _) ht.ne',
      mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      Nat.cast_add,Nat.cast_one,Nat.cast_sum,add_zero]
    ring

/-- Comparing the original fitted likelihood with its true feasible
candidate yields the finite scalar inequality used in noise consistency. -/
theorem actual_comparison (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec)
    (t t₀ : ℝ) (lam lam₀ : L → ℝ) (ht : 0 < t) (ht₀ : 0 < t₀)
    (hlam : ∀ l, t ≤ lam l) (hlam₀ : ∀ l, t₀ ≤ lam₀ l) (y : Obs m rep → ℝ)
    (restricted : Bool) (hν : 0 < degrees restricted m rep X)
    (hfit : objective restricted m rep X t lam y ≤ objective restricted m rep X t₀ lam₀ y) :
    Real.log t+(errorEnergy m rep X y/(degrees restricted m rep X : ℝ))/t ≤
      Real.log t₀+(errorEnergy m rep X y/(degrees restricted m rep X : ℝ))/t₀+
        (logPenalty restricted m t₀ lam₀+factorCost m rep X lam₀ y)/(degrees restricted m rep X : ℝ) := by
  have hh := (noise_lower_bound m hm rep hrep l₀ X hX hXi t lam ht hlam y restricted).trans hfit
  rw [candidate_identity m hm rep hrep l₀ X hX hXi t₀ lam₀ ht₀ hlam₀ y restricted] at hh
  have hn : (0 : ℝ)<degrees restricted m rep X := by exact_mod_cast hν
  have hd := div_le_div_of_nonneg_right hh hn.le
  convert hd using 1 <;> field_simp [hn.ne'] <;> ring

end BalancedCrossedNoiseComparison
end ResidualProcesses

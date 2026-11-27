import ResidualProcesses.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset Filter Topology
open scoped BigOperators

namespace ResidualProcesses
namespace Likelihood

/-- Twice the negative scalar profile/restricted log likelihood, up to constants.
`ν = m` for ML and `ν = m - 1` for REML. `a = S / ν`. -/
noncomputable def scaleLoss (ν a z : ℝ) : ℝ := ν * Real.log z + ν * a / z

/-- Global optimality of the actual variance estimator, not merely a score equation. -/
theorem scaleLoss_minimized (ν a z : ℝ) (hν : 0 ≤ ν) (ha : 0 < a) (hz : 0 < z) :
    scaleLoss ν a a ≤ scaleLoss ν a z := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hz)
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hz)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hν
  unfold scaleLoss
  rw [mul_div_cancel_right₀ _ (ne_of_gt ha)]
  simp only [div_eq_mul_inv] at *
  nlinarith

/-- Global optimum when the two unconstrained variance estimates satisfy v ≥ w. -/
theorem interior_minimized (ν a b v w : ℝ) (hν : 0 ≤ ν)
    (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (hw : 0 < w) :
    scaleLoss ν a a + scaleLoss ν b b ≤ scaleLoss ν a v + scaleLoss ν b w := by
  exact add_le_add (scaleLoss_minimized ν a v hν ha hv)
    (scaleLoss_minimized ν b w hν hb hw)

/-- The constraint-violating case pools the two sums of squares. -/
theorem pooled_minimized (ν a b v w : ℝ) (hν : 0 ≤ ν)
    (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w) (hwv : w ≤ v) :
    scaleLoss ν a ((a+b)/2) + scaleLoss ν b ((a+b)/2) ≤
      scaleLoss ν a v + scaleLoss ν b w := by
  have ht : 0 < (a+b)/2 := by linarith
  have hv : 0 < v := lt_of_lt_of_le hw hwv
  have hlogv := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have hlogw := Real.log_le_sub_one_of_pos (div_pos ht hw)
  rw [Real.log_div (ne_of_gt ht) (ne_of_gt hv)] at hlogv
  rw [Real.log_div (ne_of_gt ht) (ne_of_gt hw)] at hlogw
  have hmv := mul_le_mul_of_nonneg_left hlogv hν
  have hmw := mul_le_mul_of_nonneg_left hlogw hν
  have hrec : 0 ≤ 1 / w - 1 / v := by
    have := one_div_le_one_div_of_le hw hwv
    linarith
  have hprod := mul_nonneg (mul_nonneg hν (sub_nonneg.mpr hab)) hrec
  have hp : ν * a / ((a+b)/2) + ν * b / ((a+b)/2) = 2 * ν := by
    have hab0 : a + b ≠ 0 := by linarith
    field_simp
  unfold scaleLoss
  rw [show ν * Real.log ((a+b)/2) + ν*a/((a+b)/2) +
      (ν*Real.log ((a+b)/2) + ν*b/((a+b)/2)) =
      2*ν*Real.log ((a+b)/2) + (ν*a/((a+b)/2) + ν*b/((a+b)/2)) by ring, hp]
  simp only [div_eq_mul_inv] at *
  nlinarith

/-- Squared-error decomposition establishes the sample-mean maximizer. -/
theorem sum_squares_mean (m : ℕ) (hm : m ≠ 0) (x : Fin m → ℝ) (c : ℝ) :
    ∑ i, (x i - c)^2 =
      (∑ i, (x i - (∑ j, x j) / m)^2) +
      m * (c - (∑ j, x j) / m)^2 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Likelihood
end ResidualProcesses

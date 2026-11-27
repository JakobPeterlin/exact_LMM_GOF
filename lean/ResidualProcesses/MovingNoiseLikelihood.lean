import ResidualProcesses.LikelihoodPrediction

/-! Scalar likelihood comparison with a varying pseudo-true noise variance.
This supplies the triangular step needed under omitted random slopes; it does
not assume a constant noise limit or correct specification of the covariance. -/

open MeasureTheory Filter Topology
set_option autoImplicit false

namespace ResidualProcesses
namespace MovingNoiseLikelihood

open LikelihoodPrediction StochasticBounds
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Scaling the scalar likelihood by its positive moving target makes its
unique limiting minimizer one. The remainder is the actual objective cost. -/
theorem relative_consistency (P : ℕ → Measure Ω)
    (a t z : ℕ → Ω → ℝ) (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (ha : Converges P (fun n ω ↦ a n ω/s n) 1) (hz : Small P z)
    (hfinite : ∀ n, ∀ᵐ ω ∂P n, 0 < a n ω ∧ 0 < t n ω ∧
      Real.log (t n ω)+a n ω/t n ω ≤ Real.log (s n)+a n ω/s n+z n ω) :
    Converges P (fun n ω ↦ t n ω/s n) 1 := by
  apply (likelihood_comparison P (fun n ω ↦ a n ω/s n) (fun n ω ↦ t n ω/s n)
    (fun _ _ ↦ 0) z 1 (by norm_num) ha hz ?_).1
  intro n
  filter_upwards [hfinite n] with ω ⟨haω,htω,hfit⟩
  refine ⟨div_pos haω (hs n),div_pos htω (hs n),le_rfl,?_⟩
  rw [Real.log_div htω.ne' (hs n).ne',div_div_div_cancel_right₀ (hs n).ne']
  simp only [Real.log_one,div_one,add_zero,zero_add]
  linarith

/-- A uniformly bounded positive moving target converts relative consistency
to absolute pseudo-variance consistency, even when the target does not converge. -/
theorem absolute_of_relative (P : ℕ → Measure Ω)
    (t : ℕ → Ω → ℝ) (s : ℕ → ℝ) (K : ℝ) (hs : ∀ n, 0 < s n)
    (hK : ∀ n, s n ≤ K) (hrel : Converges P (fun n ω ↦ t n ω/s n) 1) :
    Small P (fun n ω ↦ t n ω-s n) := by
  have hscale := small_const_mul P _ hrel K
  apply small_of_norm_le P _ _ hscale
  intro n ω
  have he : t n ω-s n=s n*(t n ω/s n-1) := by
    field_simp [(hs n).ne']
  rw [he]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (hs n),
    abs_of_nonneg ((hs n).le.trans (hK n))]
  exact mul_le_mul_of_nonneg_right (hK n) (abs_nonneg _)

/-- The complete scalar comparison gives the claimed moving pseudo-variance
limit directly. Sampling and the native objective must supply the premises. -/
theorem comparison (P : ℕ → Measure Ω)
    (a t z : ℕ → Ω → ℝ) (s : ℕ → ℝ) (K : ℝ) (hs : ∀ n, 0 < s n)
    (hK : ∀ n, s n ≤ K)
    (ha : Converges P (fun n ω ↦ a n ω/s n) 1) (hz : Small P z)
    (hfinite : ∀ n, ∀ᵐ ω ∂P n, 0 < a n ω ∧ 0 < t n ω ∧
      Real.log (t n ω)+a n ω/t n ω ≤ Real.log (s n)+a n ω/s n+z n ω) :
    Small P (fun n ω ↦ t n ω-s n) :=
  absolute_of_relative P t s K hs hK (relative_consistency P a t z s hs ha hz hfinite)

end MovingNoiseLikelihood
end ResidualProcesses

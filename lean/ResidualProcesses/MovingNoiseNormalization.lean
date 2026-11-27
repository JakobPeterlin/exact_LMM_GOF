import ResidualProcesses.MovingNoiseLikelihood
import ResidualProcesses.MLPrediction

/-! Passing from original-observation residual energy to actual likelihood
degrees and a bounded moving noise target. Finite initial dimensions do not
become additional model assumptions. -/
open MeasureTheory Filter Topology
set_option autoImplicit false
namespace ResidualProcesses
namespace MovingNoiseNormalization
open StochasticBounds LikelihoodPrediction
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Observation-scale concentration and the actual degree ratio imply
relative likelihood-scale energy consistency about the moving target. -/
theorem energy_transfer (P : ℕ → Measure Ω)
    (S : ℕ → Ω → ℝ) (N ν s : ℕ → ℝ) (s₀ : ℝ) (hs₀ : 0 < s₀)
    (hs : ∀ n, s₀ ≤ s n) (hN : ∀ n, N n≠0)
    (henergy : Small P (fun n ω ↦ S n ω/N n-s n))
    (hratio : Converges P (fun n _ ↦ N n/ν n) 1) :
    Converges P (fun n ω ↦ (S n ω/ν n)/s n) 1 := by
  have hdiv : Small P (fun n ω ↦ (S n ω/N n-s n)/s n) := by
    apply small_of_norm_le P _ _ (small_const_mul P _ henergy (1/s₀))
    intro n ω
    simp only [Real.norm_eq_abs,abs_div,abs_of_pos (hs₀.trans_le (hs n)),abs_mul,
      abs_of_pos (div_pos zero_lt_one hs₀)]
    have hh := div_le_div_of_nonneg_left (abs_nonneg (S n ω/N n-s n)) hs₀ (hs n)
    convert hh using 1 <;> ring
  have hh := small_add P _ _ (small_mul_bounded P _ _ hdiv (bounded_of_converges P _ 1 hratio)) hratio
  unfold Converges
  convert hh using 1
  funext n ω
  have hp := (hs₀.trans_le (hs n)).ne'
  field_simp [hN n,hp]
  <;> ring

/-- The finite likelihood inequality is required only eventually, as
positive residual energy and positive likelihood degrees follow on a tail. -/
theorem comparison_eventually (P : ℕ → Measure Ω)
    (a t z : ℕ → Ω → ℝ) (s : ℕ → ℝ) (K : ℝ) (hs : ∀ n, 0 < s n)
    (hK : ∀ n, s n ≤ K)
    (ha : Converges P (fun n ω ↦ a n ω/s n) 1) (hz : Small P z)
    (hfinite : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, 0 < a n ω ∧ 0 < t n ω ∧
      Real.log (t n ω)+a n ω/t n ω ≤ Real.log (s n)+a n ω/s n+z n ω) :
    Small P (fun n ω ↦ t n ω-s n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hfinite
  apply (MLPrediction.small_shift_iff P _ N).mp
  exact MovingNoiseLikelihood.comparison (fun n ↦ P (n+N)) (fun n ↦ a (n+N))
    (fun n ↦ t (n+N)) (fun n ↦ z (n+N)) (fun n ↦ s (n+N)) K
    (fun n ↦ hs (n+N)) (fun n ↦ hK (n+N))
    ((MLPrediction.small_shift_iff P _ N).mpr ha) ((MLPrediction.small_shift_iff P _ N).mpr hz)
    (fun n ↦ hN (n+N) (by omega))
end MovingNoiseNormalization
end ResidualProcesses

import ResidualProcesses.PooledBoundaryConsistency
import ResidualProcesses.BoundaryLikelihoodUniqueness

/-! Every global unequal-degrees one-level likelihood fit inherits the
Gaussian relative-consistency result; its explicit optimizer is proved,
not imposed. Original balanced-design spectral coordinates remain separate. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
set_option autoImplicit false

namespace ResidualProcesses
namespace PooledGlobalConsistency

open BoundaryLikelihood StochasticBounds LikelihoodPrediction PredictionMatrices

/-- A nonempty standard Gaussian vector has strictly positive energy almost surely. -/
theorem gaussian_energy_positive {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ) (hd : 0 < d)
    (ε : Ω → Fin d → ℝ)
    (hlaw : IdentDistrib ε id P (RandomLMMKernels.standardNormalLaw (Fin d))) :
    ∀ᵐ ω ∂P, 0 < sqNorm (ε ω) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hp := ProjectedMoments.gaussian_projection_energy_positive (1 : Matrix (Fin d) (Fin d) ℝ) one_ne_zero
  simp only [Matrix.one_mulVec] at hp
  exact hlaw.symm.ae_snd (measurableSet_lt measurable_const (by unfold sqNorm; fun_prop)) hp

/-- Gaussian sampling and global constrained optimality, with the actual
unequal denominator offsets, imply relative consistency for every fit. -/
theorem global_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d e : ℕ → ℕ) (hd : ∀ n, 0 < d n) (he : ∀ n, 0 < e n)
    (hdlim : Tendsto d atTop atTop) (helim : Tendsto e atTop atTop) (k l : ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (L₀ : ℕ → ℝ) (hL : ∀ n, t₀ ≤ L₀ n)
    (ξ : (n : ℕ) → Ω → Fin (d n) → ℝ) (ε : (n : ℕ) → Ω → Fin (e n) → ℝ)
    (hξ : ∀ n, IdentDistrib (ξ n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hε : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (e n))))
    (fitL fitt : ℕ → Ω → ℝ) (ht : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      loss ((d n : ℝ)+k) (L₀ n*sqNorm (ξ n ω)) (fitL n ω)+
        loss ((e n : ℝ)+l) (t₀*sqNorm (ε n ω)) (fitt n ω) ≤
      loss ((d n : ℝ)+k) (L₀ n*sqNorm (ξ n ω)) a+
        loss ((e n : ℝ)+l) (t₀*sqNorm (ε n ω)) b) :
    Converges P (fun n ω ↦ fitL n ω/L₀ n) 1 ∧
      Converges P (fun n ω ↦ fitt n ω/t₀) 1 := by
  have hcons := PooledBoundaryConsistency.pooled_consistency P d e hd he hdlim helim k l t₀ ht₀ L₀ hL ξ ε hξ hε
  let explicit := fun n ω ↦ estimate ((d n : ℝ)+k) ((e n : ℝ)+l)
      (L₀ n*sqNorm (ξ n ω)) (t₀*sqNorm (ε n ω))
  have heq n : ∀ᵐ ω ∂P n, (fitL n ω,fitt n ω)=explicit n ω := by
    filter_upwards [gaussian_energy_positive (P n) (d n) (hd n) (ξ n) (hξ n),
      gaussian_energy_positive (P n) (e n) (he n) (ε n) (hε n),hfit n] with ω h₁ h₂ hopt
    have hd' : (0 : ℝ)<d n := by exact_mod_cast hd n
    have he' : (0 : ℝ)<e n := by exact_mod_cast he n
    exact BoundaryLikelihoodUniqueness.estimate_unique _ _ _ _ _ _ (by positivity) (by positivity)
      (mul_pos (ht₀.trans_le (hL n)) h₁) (mul_pos ht₀ h₂) (ht n ω) (hfeasible n ω) hopt
  constructor
  · apply small_congr_ae P _ _ hcons.1
    intro n
    filter_upwards [heq n] with ω hω
    exact congrArg (fun z : ℝ × ℝ ↦ z.1/L₀ n-1) hω
  · apply small_congr_ae P _ _ hcons.2
    intro n
    filter_upwards [heq n] with ω hω
    exact congrArg (fun z : ℝ × ℝ ↦ z.2/t₀-1) hω

end PooledGlobalConsistency
end ResidualProcesses

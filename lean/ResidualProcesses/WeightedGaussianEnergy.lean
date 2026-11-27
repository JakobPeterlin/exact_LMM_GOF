import ResidualProcesses.ProjectedMoments
import ResidualProcesses.MLPrediction

/-! Gaussian energy concentration with moving covariance eigenvalues.
The bounded quantity is the normalized mean energy, not the eigenvalue;
this permits diverging omitted-slope eigenvalues. -/
open MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
namespace ResidualProcesses
namespace WeightedGaussianEnergy
open StochasticBounds LikelihoodPrediction PredictionMatrices
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A growing Gaussian dimension needs to be positive only eventually. -/
theorem relative_energy (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ → ℕ) (hdlim : Tendsto d atTop atTop)
    (ξ : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ξ n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n)))) :
    Converges P (fun n ω ↦ sqNorm (ξ n ω)/(d n : ℝ)) 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Filter.tendsto_atTop.1 hdlim) 1)
  apply (MLPrediction.small_shift_iff P _ N).mp
  exact ProjectedMoments.normal_energy_converges (fun n ↦ P (n+N)) (fun n ↦ d (n+N))
    (fun n ↦ by have := hN (n+N) (by omega); omega)
    (hdlim.comp (tendsto_add_atTop_nat N)) (fun n ↦ ξ (n+N)) (fun n ↦ hlaw (n+N))

/-- Uniformly bounded deterministic weights preserve energy concentration. -/
theorem weighted_relative (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ → ℕ) (hdlim : Tendsto d atTop atTop)
    (ξ : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ξ n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (w : ℕ → ℝ) (K : ℝ) (hw : ∀ n, |w n| ≤ K) :
    Small P (fun n ω ↦ w n*(sqNorm (ξ n ω)/(d n : ℝ)-1)) := by
  have hh := small_const_mul P _ (relative_energy P d hdlim ξ hlaw) K
  apply small_of_norm_le P _ _ hh
  intro n ω
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hw n).trans (le_abs_self K)) (abs_nonneg _)

/-- Centered energy concentrates if eigenvalue times rank, divided by the
normalizer, stays bounded. No independence from another block is required. -/
theorem centered_energy (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ → ℕ) (hdlim : Tendsto d atTop atTop)
    (ξ : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ξ n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (c : ℕ → ℝ) (K : ℝ) (hc : ∀ n, |c n*(d n : ℝ)| ≤ K) :
    Small P (fun n ω ↦ c n*sqNorm (ξ n ω)-c n*(d n : ℝ)) := by
  have hh := weighted_relative P d hdlim ξ hlaw (fun n ↦ c n*(d n : ℝ)) K hc
  convert hh using 1
  funext n ω
  by_cases hd : d n=0
  · have hsq : sqNorm (ξ n ω)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact False.elim (by have := i.isLt; omega)
    simp only [hd,Nat.cast_zero,hsq,mul_zero,sub_self,zero_mul]
  · have hd' : (d n : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
    field_simp
    <;> ring

end WeightedGaussianEnergy
end ResidualProcesses

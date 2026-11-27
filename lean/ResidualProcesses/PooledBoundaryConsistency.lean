import ResidualProcesses.BoundaryLikelihood
import ResidualProcesses.ProjectedMoments

/-! Gaussian consistency of the unequal-degrees pooled one-level estimator.
The degrees may have the fixed ML offsets; no relative growth-rate condition
or exclusion of zero true random-effect variance is needed. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
set_option autoImplicit false

namespace ResidualProcesses
namespace PooledBoundaryConsistency

open BoundaryLikelihood StochasticBounds LikelihoodPrediction PredictionMatrices

/-- Fixed ML denominator offsets do not change Gaussian energy concentration. -/
theorem gaussian_energy_offset {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop) (k : ℕ)
    (ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n)))) :
    Converges P (fun n ω ↦ sqNorm (ε n ω)/((d n : ℝ)+(k : ℝ))) 1 := by
  have he := ProjectedMoments.normal_energy_converges P d (fun n ↦ (hd n).ne') hdlim ε hlaw
  have hr : Converges P (fun n _ ↦ (d n : ℝ)/((d n : ℝ)+(k : ℝ))) 1 := by
    apply ShrinkingProbabilityBounds.deterministic_small
    have hh : Tendsto (fun n ↦ -(k : ℝ)/((d n : ℝ)+(k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ (k : ℝ)
        (tendsto_natCast_atTop_atTop.comp hdlim))
    convert hh using 1
    funext n
    have hp : (0 : ℝ)<d n := by exact_mod_cast hd n
    have hk : (0 : ℝ)<(d n : ℝ)+(k : ℝ) := by positivity
    field_simp
    ring
  have hh := mul_converges P _ _ 1 1 hr he
  simp only [one_mul] at hh
  convert hh using 1
  funext n ω
  have hp : (0 : ℝ)<d n := by exact_mod_cast hd n
  field_simp

/-- Both fitted eigenvalues of the explicit constrained estimator converge
relatively under Gaussian eigenspace sampling. The true group eigenvalue can
vary arbitrarily above the positive noise variance, including equality. -/
theorem pooled_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d e : ℕ → ℕ) (hd : ∀ n, 0 < d n) (he : ∀ n, 0 < e n)
    (hdlim : Tendsto d atTop atTop) (helim : Tendsto e atTop atTop) (k l : ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (L₀ : ℕ → ℝ) (hL : ∀ n, t₀ ≤ L₀ n)
    (ξ : (n : ℕ) → Ω → Fin (d n) → ℝ) (ε : (n : ℕ) → Ω → Fin (e n) → ℝ)
    (hξ : ∀ n, IdentDistrib (ξ n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hε : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (e n)))) :
    let fit := fun n ω ↦ estimate ((d n : ℝ)+k) ((e n : ℝ)+l)
      (L₀ n*sqNorm (ξ n ω)) (t₀*sqNorm (ε n ω))
    Converges P (fun n ω ↦ (fit n ω).1/L₀ n) 1 ∧
      Converges P (fun n ω ↦ (fit n ω).2/t₀) 1 := by
  intro fit
  have hg := gaussian_energy_offset P d hd hdlim k ξ hξ
  have hr := gaussian_energy_offset P e he helim l ε hε
  have hgabs : StochasticBounds.Small P (fun n ω ↦ |sqNorm (ξ n ω)/((d n : ℝ)+k)-1|) := by
    simpa only [Converges,StochasticBounds.Small,Real.norm_eq_abs,abs_abs] using hg
  have hrabs : StochasticBounds.Small P (fun n ω ↦ |sqNorm (ε n ω)/((e n : ℝ)+l)-1|) := by
    simpa only [Converges,StochasticBounds.Small,Real.norm_eq_abs,abs_abs] using hr
  have hall := small_add P _ _ hgabs hrabs
  have hb n ω : |(fit n ω).1/L₀ n-1| ≤
      |sqNorm (ξ n ω)/((d n : ℝ)+k)-1|+|sqNorm (ε n ω)/((e n : ℝ)+l)-1| ∧
      |(fit n ω).2/t₀-1| ≤
      |sqNorm (ξ n ω)/((d n : ℝ)+k)-1|+|sqNorm (ε n ω)/((e n : ℝ)+l)-1| := by
    have hd' : (0 : ℝ)<d n := by exact_mod_cast hd n
    have he' : (0 : ℝ)<e n := by exact_mod_cast he n
    have hL₀ : 0 < L₀ n := ht₀.trans_le (hL n)
    have h := estimate_relative_error ((d n : ℝ)+k) ((e n : ℝ)+l)
      (L₀ n*sqNorm (ξ n ω)) (t₀*sqNorm (ε n ω)) (L₀ n) t₀ (by positivity) (by positivity)
      (mul_nonneg hL₀.le (sqNorm_nonneg _)) (mul_nonneg ht₀.le (sqNorm_nonneg _)) ht₀ (hL n)
    have hq₁ : ((L₀ n*sqNorm (ξ n ω))/((d n : ℝ)+k))/L₀ n=sqNorm (ξ n ω)/((d n : ℝ)+k) := by field_simp
    have hq₂ : ((t₀*sqNorm (ε n ω))/((e n : ℝ)+l))/t₀=sqNorm (ε n ω)/((e n : ℝ)+l) := by field_simp
    rw [hq₁,hq₂] at h
    have hmax : max |sqNorm (ξ n ω)/((d n : ℝ)+k)-1| |sqNorm (ε n ω)/((e n : ℝ)+l)-1| ≤
        |sqNorm (ξ n ω)/((d n : ℝ)+k)-1|+|sqNorm (ε n ω)/((e n : ℝ)+l)-1| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    exact ⟨h.1.trans hmax,h.2.trans hmax⟩
  constructor
  · apply small_of_norm_le P _ _ hall
    intro n ω
    simpa only [Real.norm_eq_abs] using (hb n ω).1.trans (le_abs_self _)
  · apply small_of_norm_le P _ _ hall
    intro n ω
    simpa only [Real.norm_eq_abs] using (hb n ω).2.trans (le_abs_self _)

end PooledBoundaryConsistency
end ResidualProcesses

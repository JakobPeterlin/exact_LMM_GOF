import ResidualProcesses.BalancedCrossedGrowth

/-! The native true-candidate log determinant is negligible in complete
crossing under bounded original component variances. No comparable growth
rates across levels or log(n) rank restriction are imposed. -/

open Matrix Finset Filter Topology
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedCrossedLogPenalty

open BalancedCrossedCounts BalancedCrossedGrowth

/-- A positive quantity bounded linearly in a diverging size has a negligible
logarithm per unit size, uniformly over the bounded multiplier. -/
theorem log_over_growth (N x : ℕ → ℝ) (hN : ∀ n, 0 < N n)
    (hNl : Tendsto N atTop atTop) (K : ℝ) (hK : 0 < K)
    (hx : ∀ n, 1 ≤ x n) (hupper : ∀ n, x n ≤ 1+K*N n) :
    Tendsto (fun n ↦ Real.log (x n)/N n) atTop (𝓝 0) := by
  have hr : Tendsto (fun n ↦ 1/N n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNl
  have hh := LikelihoodPrediction.rank_log_penalty (fun n ↦ 1/N n)
    (fun n ↦ div_nonneg zero_le_one (hN n).le) hr K hK
  have he : (fun n ↦ (1/N n)*Real.log (1+K/(1/N n)))=
      (fun n ↦ Real.log (1+K*N n)/N n) := by
    funext n
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [he] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro n
    exact div_nonneg (Real.log_nonneg (hx n)) (hN n).le
  · intro n
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith [hx n]) (hupper n)) (hN n).le

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Each centred-factor log penalty vanishes under the original bounded
component-variance envelope, even if that level grows much faster than another. -/
theorem factor_penalty_zero [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop)
    (t K : ℝ) (ht : 0 < t) (hK : 0 < K) (lam : ℕ → L → ℝ)
    (hlam : ∀ n l, t ≤ lam n l)
    (hupper : ∀ n l, lam n l ≤ t+K*groupSize (m n) (rep n) l) (l : L) :
    Tendsto (fun n ↦ (((m n l-1 : ℕ) : ℝ)*Real.log (lam n l/t))/
      (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 0) := by
  have hk n := group_size_positive (m n) (hm n) (rep n) (hrep n) l
  have hx n : 1 ≤ lam n l/t := (le_div_iff₀ ht).mpr (by simpa using hlam n l)
  have hu n : lam n l/t ≤ 1+(K/t)*groupSize (m n) (rep n) l := by
    apply (div_le_iff₀ ht).mpr
    convert hupper n l using 1 <;> field_simp <;> ring
  have hh := log_over_growth (fun n ↦ groupSize (m n) (rep n) l) (fun n ↦ lam n l/t) hk
    (group_size_growth m hm rep hrep hmlim l) (K/t) (div_pos hK ht) hx hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro n
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hx n))) (Nat.cast_nonneg _)
  · intro n
    have hn : (0 : ℝ)<Fintype.card (Obs (m n) (rep n)) := by
      exact_mod_cast observation_positive (m n) (hm n) (rep n) (hrep n)
    have hb := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le (m n l) 1) : ((m n l-1 : ℕ) : ℝ) ≤ (m n l : ℝ))
        (Real.log_nonneg (hx n))) hn.le
    have he : Real.log (lam n l/t)/groupSize (m n) (rep n) l=
        (m n l : ℝ)*Real.log (lam n l/t)/(Fintype.card (Obs (m n) (rep n)) : ℝ) := by
      rw [groupSize,div_div_eq_mul_div]
      ring
    change (((m n l-1 : ℕ) : ℝ)*Real.log (lam n l/t))/(Fintype.card (Obs (m n) (rep n)) : ℝ) ≤ Real.log (lam n l/t)/groupSize (m n) (rep n) l
    rw [he]
    exact hb

/-- The constant-space eigenvalue has the original trace-scale envelope. -/
theorem constant_envelope (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (t K : ℝ) (hK : 0 ≤ K) (lam : L → ℝ)
    (hupper : ∀ l, lam l ≤ t+K*groupSize m rep l) :
    SpectralBoundaryLikelihood.constantEigenvalue t lam ≤
      t+(Fintype.card L : ℝ)*K*(Fintype.card (Obs m rep) : ℝ) := by
  have hk l : groupSize m rep l ≤ (Fintype.card (Obs m rep) : ℝ) := by
    apply div_le_self (Nat.cast_nonneg _)
    exact_mod_cast hm l
  have hs : (∑ l, (lam l-t)) ≤ ∑ _l : L, K*(Fintype.card (Obs m rep) : ℝ) := by
    apply Finset.sum_le_sum
    intro l hl
    have hh := mul_le_mul_of_nonneg_left (hk l) hK
    linarith [hupper l]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  dsimp only [SpectralBoundaryLikelihood.constantEigenvalue]
  nlinarith

/-- The single fitted constant-space log term is negligible on the original
observation scale, including a singular random-effect component covariance. -/
theorem constant_penalty_zero [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (t K : ℝ) (ht : 0 < t) (hK : 0 < K) (lam : ℕ → L → ℝ)
    (hlam : ∀ n l, t ≤ lam n l)
    (hupper : ∀ n l, lam n l ≤ t+K*groupSize (m n) (rep n) l) :
    Tendsto (fun n ↦ Real.log (SpectralBoundaryLikelihood.constantEigenvalue t (lam n)/t)/
      (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 0) := by
  have hNc : Tendsto (fun n ↦ (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (observation_growth m hm rep hrep l₀ (hmlim l₀))
  have hc : (0 : ℝ)<Fintype.card L := by exact_mod_cast Fintype.card_pos
  apply log_over_growth (fun n ↦ (Fintype.card (Obs (m n) (rep n)) : ℝ))
    (fun n ↦ SpectralBoundaryLikelihood.constantEigenvalue t (lam n)/t)
    (fun n ↦ by exact_mod_cast observation_positive (m n) (hm n) (rep n) (hrep n)) hNc
    ((Fintype.card L : ℝ)*K/t) (div_pos (mul_pos hc hK) ht)
  · intro n
    apply (le_div_iff₀ ht).mpr
    simp only [one_mul,SpectralBoundaryLikelihood.constantEigenvalue]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun l _ ↦ sub_nonneg.mpr (hlam n l)))
  · intro n
    apply (div_le_iff₀ ht).mpr
    convert constant_envelope (m n) (hm n) (rep n) (hrep n) t K hK.le (lam n) (hupper n) using 1 <;> field_simp <;> ring

/-- The complete native ML or REML true-candidate log penalty is negligible
per observation, with no additional balance between diverging levels. -/
theorem total_penalty_zero [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (t K : ℝ) (ht : 0 < t) (hK : 0 < K) (lam : ℕ → L → ℝ)
    (hlam : ∀ n l, t ≤ lam n l)
    (hupper : ∀ n l, lam n l ≤ t+K*groupSize (m n) (rep n) l) (restricted : Bool) :
    Tendsto (fun n ↦ BalancedCrossedNoiseComparison.logPenalty restricted (m n) t (lam n)/
      (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 0) := by
  have hs := tendsto_finsetSum Finset.univ
    (fun l _ ↦ factor_penalty_zero m hm rep hrep hmlim t K ht hK lam hlam hupper l)
  simp only [Finset.sum_const_zero] at hs
  have hc := constant_penalty_zero m hm rep hrep hmlim l₀ t K ht hK lam hlam hupper
  cases restricted
  · simpa only [BalancedCrossedNoiseComparison.logPenalty,Bool.false_eq_true,ite_false,
      add_div,Finset.sum_div,add_zero] using hs.add hc
  · simpa only [BalancedCrossedNoiseComparison.logPenalty,ite_true,add_zero,Finset.sum_div] using hs

/-- Normalisation by the actual likelihood degrees preserves the vanishing
true-candidate penalty. -/
theorem likelihood_penalty_zero {F : Type*} [Fintype F] [DecidableEq F] [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (X : (n : ℕ) → Matrix (Obs (m n) (rep n)) F ℝ)
    (hX : ∀ n l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (m n) (rep n)) l).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec)
    (t K : ℝ) (ht : 0 < t) (hK : 0 < K) (lam : ℕ → L → ℝ)
    (hlam : ∀ n l, t ≤ lam n l)
    (hupper : ∀ n l, lam n l ≤ t+K*groupSize (m n) (rep n) l) (restricted : Bool) :
    Tendsto (fun n ↦ BalancedCrossedNoiseComparison.logPenalty restricted (m n) t (lam n)/
      (BalancedCrossedNoiseComparison.degrees restricted (m n) (rep n) (X n) : ℝ)) atTop (𝓝 0) := by
  have hh := (total_penalty_zero m hm rep hrep hmlim l₀ t K ht hK lam hlam hupper restricted).div
    (degrees_fraction_one m hm rep hrep hmlim l₀ X hX hXi restricted) (by norm_num : (1 : ℝ) ≠ 0)
  have hn n : (Fintype.card (Obs (m n) (rep n)) : ℝ)≠0 := by
    exact_mod_cast (observation_positive (m n) (hm n) (rep n) (hrep n)).ne'
  norm_num only [zero_div] at hh
  convert hh using 1
  funext n
  exact (div_div_div_cancel_right₀ (hn n) _ _).symm

end BalancedCrossedLogPenalty
end ResidualProcesses

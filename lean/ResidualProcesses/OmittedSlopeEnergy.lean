import ResidualProcesses.OmittedSlopeSampling
import ResidualProcesses.OmittedSlopeGrowth
import ResidualProcesses.WeightedGaussianEnergy

/-! Native omitted-slope residual-energy concentration about its moving
pseudo-variance. Diverging covariance eigenvalues are allowed: bounded slope
variance and growing group counts supply the necessary normalized bounds. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ResidualProcesses
namespace OmittedSlopeEnergy
open BalancedCrossedCounts BalancedCrossedGrowth RepeatedProfileDesign
open OmittedSlopeGeometry OmittedSlopeGrowth OmittedSlopeSampling
open GaussianMatrixTransforms GaussianEigenspaceSampling OrthogonalBlockBasis
open PredictionMatrices LikelihoodPrediction StochasticBounds
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [MeasurableSpace Ω]

/-- Original response sampling gives S/n-(sigma^2+kappa*tau_n^2) -> 0
without assuming that tau_n^2 converges or that the working covariance is true. -/
theorem residual_energy_consistency
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L)
    (t : ℝ) (ht : 0 < t) (u : ℕ → L → ℝ)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=trueCovariance (m n) (3*s n) (profile (s n)) l t (u n) (tau n))
    (beta : ℕ → Unit ⊕ Unit → ℝ) :
    Small P (fun n ω ↦ sqNorm (R (m n) (3*s n) (profile (s n)) *ᵥ
      (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω))/
      (Fintype.card (Obs (m n) (3*s n)) : ℝ)-(t+(2/3 : ℝ)*tau n)) := by
  let N := fun n ↦ Fintype.card (Obs (m n) (3*s n))
  let QE := fun n ↦ E (m n) (3*s n) (profile (s n)) l
  let QH := fun n ↦ H (m n) (3*s n) (profile (s n)) l
  let d := fun n ↦ dimension (QE n)
  let h := fun n ↦ dimension (QH n)
  let b := fun n ↦ slopeScale (m n) (3*s n) (profile (s n)) l
  let lam := fun n ↦ t+tau n*b n
  let zE := fun n ω ↦ standardized (QE n) (lam n) *ᵥ ε n ω
  let zH := fun n ω ↦ standardized (QH n) t *ᵥ ε n ω
  let y := fun n ω ↦ BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω
  have hp n : 0 < 3*s n := by have := hs n; omega
  have hn n : (0 : ℝ) < N n := by exact_mod_cast observation_positive (m n) (hm n) (3*s n) (hp n)
  have hmp n : (0 : ℝ) < m n l := by exact_mod_cast hm n l
  have hb n : 0 < b n := slopeScale_positive (m n) (hm n) _ _ (repeated_energy_positive _ (hs n)) l
  have hlam n : 0 < lam n := ht.trans_le (le_add_of_nonneg_right (mul_nonneg (htau n) (hb n).le))
  have hsample n := block_sampling (P n) (m n) (hm n) (3*s n) (hp n) (profile (s n))
    (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l t ht (u n) (tau n) (htau n)
    (ε n) (hmε n) (hε n) (hmean n) (hcov n) (beta n)
  have heLaw n : IdentDistrib (zE n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))) := (hsample n).1
  have hhLaw n : IdentDistrib (zH n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (h n))) := (hsample n).2.1
  have hdlim := (dimensions_growth m hm s hs hmlim l).1
  have hhlim := (dimensions_growth m hm s hs hmlim l).2
  have hsum n : d n+h n+1+1+∑ r, (m n r-1)=N n := by
    have he := E_rank (m n) (hm n) (3*s n) (profile (s n)) (repeated_energy_positive _ (hs n)) l
    have hd : d n+1=m n l := by
      dsimp only [d,QE]
      rw [dimension_rank _ (E_projector _ _ _ _).1 (E_projector _ _ _ _).2]
      exact he
    have hh := H_dimension (m n) (hm n) (s n) (hs n) l
    change h n+m n l+1+∑ r, (m n r-1)=N n at hh
    omega
  have hdN n : (d n : ℝ)/(N n : ℝ) ≤ 1 := by
    apply (div_le_one (hn n)).mpr
    exact_mod_cast (by have := hsum n; omega : d n ≤ N n)
  have hhN n : (h n : ℝ)/(N n : ℝ) ≤ 1 := by
    apply (div_le_one (hn n)).mpr
    exact_mod_cast (by have := hsum n; omega : h n ≤ N n)
  have hfrac n : (d n : ℝ)*b n/(N n : ℝ)=(2/3 : ℝ)*(1-1/(m n l : ℝ)) :=
    slope_energy_fraction (m n) (hm n) (s n) (hs n) l
  have hcE n : |(lam n/(N n : ℝ))*(d n : ℝ)| ≤ t+(2/3 : ℝ)*K := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (hlam n).le (hn n).le) (Nat.cast_nonneg _))]
    have he : (lam n/(N n : ℝ))*(d n : ℝ)=
        t*((d n : ℝ)/(N n : ℝ))+tau n*((d n : ℝ)*b n/(N n : ℝ)) := by dsimp only [lam]; ring
    rw [he,hfrac]
    have ha := mul_le_mul_of_nonneg_left (hdN n) ht.le
    have hq : (1 : ℝ)-1/(m n l : ℝ) ≤ 1 := sub_le_self _ (div_nonneg zero_le_one (hmp n).le)
    have hq0 : (0 : ℝ) ≤ 1-1/(m n l : ℝ) := by
      apply sub_nonneg.mpr
      exact (div_le_one (hmp n)).mpr (by exact_mod_cast hm n l)
    have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (htau n) (by norm_num : (0 : ℝ) ≤ 2/3))
    have hu := mul_le_mul_of_nonneg_left (hupper n) (by norm_num : (0 : ℝ) ≤ 2/3)
    nlinarith
  have hcH n : |(t/(N n : ℝ))*(h n : ℝ)| ≤ t := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg ht.le (hn n).le) (Nat.cast_nonneg _))]
    have hh := mul_le_mul_of_nonneg_left (hhN n) ht.le
    convert hh using 1 <;> ring
  have heSmall := WeightedGaussianEnergy.centered_energy P d hdlim zE heLaw
    (fun n ↦ lam n/(N n : ℝ)) (t+(2/3 : ℝ)*K) hcE
  have hhSmall := WeightedGaussianEnergy.centered_energy P h hhlim zH hhLaw
    (fun n ↦ t/(N n : ℝ)) t hcH
  have hdfrac : Tendsto (fun n ↦ (d n : ℝ)/(N n : ℝ)) atTop (𝓝 0) := by
    simpa only [d,QE,E_dimension _ (hm _) _ (hs _)] using
      factor_fraction_zero m hm (fun n ↦ 3*s n) hp hmlim l
  have hhfrac : Tendsto (fun n ↦ (h n : ℝ)/(N n : ℝ)) atTop (𝓝 1) := H_fraction m hm s hs hmlim l
  have hmean1 : Small P (fun n _ ↦ t*((d n : ℝ)/(N n : ℝ)+(h n : ℝ)/(N n : ℝ)-1)) := by
    apply ShrinkingProbabilityBounds.deterministic_small
    have hh := (tendsto_const_nhds (x := t)).mul ((hdfrac.add hhfrac).sub (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [zero_add,sub_self,mul_zero] using hh
  have hbound : Small P (fun n _ ↦ ((2/3 : ℝ)*K)/(m n l : ℝ)) := by
    apply ShrinkingProbabilityBounds.deterministic_small
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hmlim l))
  have hmean2 : Small P (fun n _ ↦ -(2/3 : ℝ)*tau n/(m n l : ℝ)) := by
    apply small_of_norm_le P _ _ hbound
    intro n ω
    simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_pos (hmp n),
      abs_of_nonneg (htau n),abs_of_nonneg hK]
    norm_num
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hupper n) (by norm_num)) (hmp n).le
  have htotal := small_add P _ _ (small_add P _ _ heSmall hhSmall) (small_add P _ _ hmean1 hmean2)
  convert htotal using 1
  funext n ω
  change sqNorm (R (m n) (3*s n) (profile (s n)) *ᵥ y n ω)/(N n : ℝ)-(t+(2/3 : ℝ)*tau n)=_
  rw [residual_energy (m n) (hm n) (3*s n) (hp n) (profile (s n)) (sum_profile (s n)) l]
  rw [(hsample n).2.2.1 ω,(hsample n).2.2.2 ω]
  change (lam n*sqNorm (zE n ω)+t*sqNorm (zH n ω))/(N n : ℝ)-(t+(2/3 : ℝ)*tau n)=_
  have he : (lam n/(N n : ℝ))*(d n : ℝ)=t*((d n : ℝ)/(N n : ℝ))+
      tau n*((2/3 : ℝ)*(1-1/(m n l : ℝ))) := by
    rw [← hfrac]
    dsimp only [lam]
    ring
  rw [he]
  ring

end OmittedSlopeEnergy
end ResidualProcesses

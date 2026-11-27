import ResidualProcesses.OmittedSlopeFactorSampling
import ResidualProcesses.OmittedSlopeEnergy
import ResidualProcesses.FiniteProbabilitySums

/-! Actual intercept-factor candidate costs under omitted slopes. Gaussian
factor laws are derived from the original covariance, and the increasing
noise candidate only reduces each nonnegative quadratic cost. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ResidualProcesses
namespace OmittedSlopeCandidateMoments
open BalancedCrossedCounts BalancedCrossedGrowth RepeatedProfileDesign
open OmittedSlopeGeometry OmittedSlopeGrowth OmittedSlopeFactorSampling
open GaussianMatrixTransforms GaussianEigenspaceSampling OrthogonalBlockBasis
open PredictionMatrices LikelihoodPrediction StochasticBounds BalancedCrossedNoiseComparison
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [MeasurableSpace Ω]

/-- The actual candidate factor cost is negligible relative to ML or REML
degrees, including zero intercept variances and arbitrary group-count growth. -/
theorem factor_cost_small
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L)
    (t : ℝ) (ht : 0 < t) (u : ℕ → L → ℝ) (hu : ∀ n r, 0 ≤ u n r) (tau : ℕ → ℝ)
    (v : ℕ → ℝ) (hv : ∀ n, t ≤ v n)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=trueCovariance (m n) (3*s n) (profile (s n)) l t (u n) (tau n))
    (beta : ℕ → Unit ⊕ Unit → ℝ) (restricted : Bool) :
    let X := fun n ↦ within (m n) (3*s n) (profile (s n))
    let y := fun n ω ↦ BalancedFixedSpace.design (X n) *ᵥ beta n+ε n ω
    Small P (fun n ω ↦ factorCost (m n) (3*s n) (X n)
      (fun r ↦ v n+groupSize (m n) (3*s n) r*u n r) (y n ω)/
      (degrees restricted (m n) (3*s n) (X n) : ℝ)) := by
  dsimp only
  let X := fun n ↦ within (m n) (3*s n) (profile (s n))
  let y := fun n ω ↦ BalancedFixedSpace.design (X n) *ᵥ beta n+ε n ω
  let N := fun n ↦ Fintype.card (Obs (m n) (3*s n))
  let ν := fun n ↦ degrees restricted (m n) (3*s n) (X n)
  have hp n : 0 < 3*s n := by have := hs n; omega
  have hn n : (0 : ℝ) < N n := by exact_mod_cast observation_positive (m n) (hm n) (3*s n) (hp n)
  have hX n r := intercept_within (m n) (3*s n) (profile (s n)) (sum_profile (s n)) r
  have hXi n := design_injective (m n) (hm n) (3*s n) (hp n) (profile (s n))
    (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l
  have hfrac := degrees_fraction_one m hm (fun n ↦ 3*s n) hp hmlim l X hX hXi restricted
  have hratio : Converges P (fun n _ ↦ (N n : ℝ)/(ν n : ℝ)) 1 := by
    apply ShrinkingProbabilityBounds.deterministic_small
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).div hfrac (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [Pi.div_apply,one_div_one,one_div_div,sub_self] using hh.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hrSmall r : Small P (fun n ω ↦ BalancedCrossedLikelihood.factorEnergy (m n) (3*s n) (X n) (y n ω) r/
      (v n+groupSize (m n) (3*s n) r*u n r)/(ν n : ℝ)) := by
    let Q := fun n ↦ BalancedCrossedFixedSpectrum.blocks (m n) (3*s n) (X n) (Sum.inr (Sum.inl r))
    let d := fun n ↦ dimension (Q n)
    let lam := fun n ↦ t+groupSize (m n) (3*s n) r*u n r
    let z := fun n ω ↦ standardized (Q n) (lam n) *ᵥ ε n ω
    have hlam n : 0 < lam n := ht.trans_le (le_add_of_nonneg_right
      (mul_nonneg (group_size_positive (m n) (hm n) (3*s n) (hp n) r).le (hu n r)))
    have hcan n : lam n ≤ v n+groupSize (m n) (3*s n) r*u n r := by dsimp only [lam]; linarith [hv n]
    have hz n := factor_sampling (P n) (m n) (hm n) (3*s n) (hp n) (profile (s n))
      (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l r t ht (u n) (hu n) (tau n)
      (ε n) (hmε n) (hε n) (hmean n) (hcov n) (beta n)
    have hlaw n : IdentDistrib (z n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))) := (hz n).1
    have he n ω : BalancedCrossedLikelihood.factorEnergy (m n) (3*s n) (X n) (y n ω) r=lam n*sqNorm (z n ω) := (hz n).2 ω
    have hd n : d n=m n r-1 := BalancedCrossedFixedSpectrum.factor_dimension (m n) (hm n) (3*s n) (hp n) (X n) r
    have hdlim : Tendsto d atTop atTop := by
      have he : d=(fun n ↦ m n r-1) := funext hd
      rw [he]
      exact BalancedOneLevelLikelihood.factor_degrees_growth (fun n ↦ m n r) (hmlim r)
    have hdf : Tendsto (fun n ↦ (d n : ℝ)/(N n : ℝ)) atTop (𝓝 0) := by
      simpa only [hd] using factor_fraction_zero m hm (fun n ↦ 3*s n) hp hmlim r
    have hdN n : d n ≤ N n := by
      have ha : m n r ≤ ∏ j, m n j := Finset.single_le_prod (fun j _ ↦ hm n j) (Finset.mem_univ r)
      have hb := ha.trans (Nat.le_mul_of_pos_right _ (hp n))
      have hc : m n r ≤ N n := by
        simpa only [N,Obs,BalancedDesign.Cells,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin] using hb
      rw [hd]
      omega
    have hw n : |((1 : ℝ)/(N n : ℝ))*(d n : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one (hn n).le) (Nat.cast_nonneg _))]
      have hh := (div_le_one (hn n)).mpr (show (d n : ℝ) ≤ N n by exact_mod_cast hdN n)
      convert hh using 1 <;> ring
    have hcenter := WeightedGaussianEnergy.centered_energy P d hdlim z hlaw (fun n ↦ 1/(N n : ℝ)) 1 hw
    have hdsmall : Small P (fun n (_ : Ω) ↦ (d n : ℝ)/(N n : ℝ)) := ShrinkingProbabilityBounds.deterministic_small P _ hdf
    have heSmall : Small P (fun n ω ↦ sqNorm (z n ω)/(N n : ℝ)) := by
      have hh := small_add P _ _ hcenter hdsmall
      convert hh using 1
      funext n ω
      ring
    have hscaled := small_mul_bounded P _ _ heSmall (bounded_of_converges P _ 1 hratio)
    have hnorm : Small P (fun n ω ↦ sqNorm (z n ω)/(ν n : ℝ)) := by
      convert hscaled using 1
      funext n ω
      field_simp [(hn n).ne']
    apply small_of_norm_le P _ _ hnorm
    intro n ω
    rw [he]
    have hleft := div_nonneg (div_nonneg (mul_nonneg (hlam n).le (sqNorm_nonneg (z n ω))) ((hlam n).trans_le (hcan n)).le) (Nat.cast_nonneg (ν n) : (0 : ℝ) ≤ ν n)
    have hright := div_nonneg (sqNorm_nonneg (z n ω)) (Nat.cast_nonneg (ν n) : (0 : ℝ) ≤ ν n)
    simp only [Real.norm_eq_abs,abs_of_nonneg hleft,abs_of_nonneg hright]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (ν n))
    apply (div_le_iff₀ ((hlam n).trans_le (hcan n))).mpr
    nlinarith [mul_le_mul_of_nonneg_right (hcan n) (sqNorm_nonneg (z n ω))]
  simpa only [factorCost,Finset.sum_div] using FiniteProbabilitySums.small_sum P _ hrSmall
end OmittedSlopeCandidateMoments
end ResidualProcesses

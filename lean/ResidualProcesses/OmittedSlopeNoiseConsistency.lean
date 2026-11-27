import ResidualProcesses.OmittedSlopeCandidateMoments
import ResidualProcesses.MovingCrossedCandidate
import ResidualProcesses.MovingNoiseNormalization
import ResidualProcesses.PooledGlobalConsistency

/-! Original ML/REML noise consistency under omitted slopes, from native
sampling, projection geometry, Gaussian energies and actual objective
comparison. No correct-specification or noise-consistency premise is used. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ResidualProcesses
namespace OmittedSlopeNoiseConsistency
open BalancedCrossedCounts BalancedCrossedGrowth RepeatedProfileDesign
open OmittedSlopeGeometry OmittedSlopeGrowth OmittedSlopeSampling
open GaussianMatrixTransforms GaussianEigenspaceSampling OrthogonalBlockBasis
open PredictionMatrices LikelihoodPrediction StochasticBounds BalancedCrossedNoiseComparison
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [MeasurableSpace Ω]

/-- An actual feasible matrix ML/REML fit beating the moving candidate has
noise error tending to zero about sigma^2+kappa*tau_n^2. Every global fit
has this comparison. Both residual and likelihood degrees need be positive
only eventually, and their growth is proved from the original layout. -/
theorem consistency
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L)
    (t U : ℝ) (ht : 0 < t) (hU : 0 < U) (u : ℕ → L → ℝ)
    (hu : ∀ n r, 0 ≤ u n r) (huU : ∀ n r, u n r ≤ U)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=trueCovariance (m n) (3*s n) (profile (s n)) l t (u n) (tau n))
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      let v := t+(2/3 : ℝ)*tau n
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X v (fun r ↦ v+groupSize (m n) (3*s n) r*u n r) y) :
    Small P (fun n ω ↦ fitt n ω-(t+(2/3 : ℝ)*tau n)) := by
  let X := fun n ↦ within (m n) (3*s n) (profile (s n))
  let y := fun n ω ↦ BalancedFixedSpace.design (X n) *ᵥ beta n+ε n ω
  let N := fun n ↦ Fintype.card (Obs (m n) (3*s n))
  let ν := fun n ↦ degrees restricted (m n) (3*s n) (X n)
  let S := fun n ω ↦ BalancedCrossedLikelihood.errorEnergy (m n) (3*s n) (X n) (y n ω)
  let v := fun n ↦ t+(2/3 : ℝ)*tau n
  let lam := fun n r ↦ v n+groupSize (m n) (3*s n) r*u n r
  let z := fun n ω ↦ (logPenalty restricted (m n) (v n) (lam n)+factorCost (m n) (3*s n) (X n) (lam n) (y n ω))/(ν n : ℝ)
  have hp n : 0 < 3*s n := by have := hs n; omega
  have hn n : (0 : ℝ) < N n := by exact_mod_cast observation_positive (m n) (hm n) (3*s n) (hp n)
  have hX n r := intercept_within (m n) (3*s n) (profile (s n)) (sum_profile (s n)) r
  have hXi n := design_injective (m n) (hm n) (3*s n) (hp n) (profile (s n))
    (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l
  have hv n : t ≤ v n := le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2/3) (htau n))
  have hvpos n : 0 < v n := ht.trans_le (hv n)
  have hvK n : v n ≤ t+(2/3 : ℝ)*K := by dsimp only [v]; nlinarith [hupper n]
  have hlam n r : v n ≤ lam n r := le_add_of_nonneg_right
    (mul_nonneg (group_size_positive (m n) (hm n) (3*s n) (hp n) r).le (hu n r))
  have hprops n := BalancedCrossedFixedSpectrum.block_properties (m n) (hm n) (3*s n) (hp n) l (X n) (hX n)
  have hSE n ω : S n ω=sqNorm (R (m n) (3*s n) (profile (s n)) *ᵥ y n ω) := by
    exact (projection_energy _ ((hprops n).1 (Sum.inr (Sum.inr ())))
      ((hprops n).2.1 (Sum.inr (Sum.inr ()))) (y n ω)).symm
  have henergy : Small P (fun n ω ↦ S n ω/(N n : ℝ)-v n) := by
    have hh := OmittedSlopeEnergy.residual_energy_consistency P m hm s hs hmlim l t ht u tau htau K hK hupper
      ε hmε hε hmean hcov beta
    convert hh using 1
    funext n ω
    rw [hSE]
  have hfrac := degrees_fraction_one m hm (fun n ↦ 3*s n) hp hmlim l X hX hXi restricted
  have hratio : Converges P (fun n _ ↦ (N n : ℝ)/(ν n : ℝ)) 1 := by
    apply ShrinkingProbabilityBounds.deterministic_small
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).div hfrac (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [Pi.div_apply,one_div_one,one_div_div,sub_self] using hh.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have ha := MovingNoiseNormalization.energy_transfer P S (fun n ↦ (N n : ℝ)) (fun n ↦ (ν n : ℝ)) v t ht hv
    (fun n ↦ (hn n).ne') henergy hratio
  have hlog : Small P (fun n _ ↦ logPenalty restricted (m n) (v n) (lam n)/(ν n : ℝ)) := by
    apply ShrinkingProbabilityBounds.deterministic_small
    exact MovingCrossedCandidate.penalty_zero m hm (fun n ↦ 3*s n) hp hmlim l X hX hXi t U ht hU v hv u hu huU restricted
  have hcost := OmittedSlopeCandidateMoments.factor_cost_small P m hm s hs hmlim l t ht u hu tau v hv
    ε hmε hε hmean hcov beta restricted
  have hz : Small P z := by simpa only [z,add_div] using small_add P _ _ hlog hcost
  apply MovingNoiseNormalization.comparison_eventually P (fun n ω ↦ S n ω/(ν n : ℝ)) fitt z v (t+(2/3 : ℝ)*K) hvpos hvK ha hz
  have hνlim := likelihood_degrees_growth m hm (fun n ↦ 3*s n) hp hmlim l X hX hXi restricted
  have hhlim := (dimensions_growth m hm s hs hmlim l).2
  filter_upwards [(Filter.tendsto_atTop.1 hνlim) 1,(Filter.tendsto_atTop.1 hhlim) 1] with n hν hH
  have hνpos : (0 : ℝ) < ν n := by exact_mod_cast hν
  have hsamp := block_sampling (P n) (m n) (hm n) (3*s n) (hp n) (profile (s n))
    (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l t ht (u n) (tau n) (htau n)
    (ε n) (hmε n) (hε n) (hmean n) (hcov n) (beta n)
  have hpositive := PooledGlobalConsistency.gaussian_energy_positive (P n) _ hH _ hsamp.2.1
  filter_upwards [hfit n,hpositive] with ω hopt hpos
  have hSpos : 0 < S n ω := by
    rw [hSE,OmittedSlopeSampling.residual_energy (m n) (hm n) (3*s n) (hp n) (profile (s n)) (sum_profile (s n)) l,
      hsamp.2.2.2 ω]
    exact add_pos_of_nonneg_of_pos (sqNorm_nonneg _) (mul_pos ht hpos)
  refine ⟨div_pos hSpos hνpos,hft n ω,?_⟩
  exact actual_comparison (m n) (hm n) (3*s n) (hp n) l (X n) (hX n) (hXi n)
    (fitt n ω) (v n) (fitL n ω) (lam n) (hft n ω) (hvpos n) (hfeasible n ω) (hlam n)
    (y n ω) restricted hν hopt
end OmittedSlopeNoiseConsistency
end ResidualProcesses

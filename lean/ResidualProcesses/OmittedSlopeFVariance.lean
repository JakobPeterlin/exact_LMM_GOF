import ResidualProcesses.OmittedSlopeFit
import ResidualProcesses.OmittedSlopeFAssembly
import ResidualProcesses.ScalarVarianceReplacement

/-! The original omitted-slope F statistic's variance-ratio limit, uniformly
in the scalar cutoff, from actual global ML/REML fitting and Gaussian
sampling. No independence of fitted variance and numerator is assumed. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeFVariance
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry OmittedSlopeContrast
open GaussianMatrixTransforms BalancedCrossedNoiseComparison StochasticBounds LikelihoodPrediction
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [MeasurableSpace Ω]

/-- Original-model uniform cdf limit for the absolute scalar F contrast.
This is stronger than pointwise convergence at the Gaussian quantile and
supplies an approximation uniform over independent reference cutoffs. -/
theorem actual_cdf
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (tau0 : ℝ) (htaulim : Tendsto tau atTop (𝓝 tau0))
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=trueCovariance (m n) (3*s n) (profile (s n)) l t u (tau n))
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a lam, 0 < a → (∀ r, a ≤ lam r) →
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X a lam y) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(P n).real {ω | |((quadratic (m n) (s n)).transpose *ᵥ
          (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω)) ()/
          (Real.sqrt (fitt n ω)*Real.sqrt (2*(Fintype.card (Obs (m n) (3*s n)) : ℝ)))| ≤ x}-
        (gaussianReal 0 (Real.toNNReal (t/(t+(2/3 : ℝ)*tau0)))).real {z | |z| ≤ x}| ≤ η := by
  have hτ0 : 0 ≤ tau0 := ge_of_tendsto' htaulim htau
  have hd : 0 < t+(2/3 : ℝ)*tau0 := by positivity
  have he := (OmittedSlopeFit.estimator_consistency P m hm s hs hmlim l t ht u hu tau htau
    K hK hupper ε hmε hε hmean hcov beta fitt fitL hft hfeasible restricted hfit).1
  have hdlim : Tendsto (fun n ↦ (t+(2/3 : ℝ)*tau n)-(t+(2/3 : ℝ)*tau0)) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := t)).add (htaulim.const_mul (2/3 : ℝ))).sub
      (tendsto_const_nhds (x := t+(2/3 : ℝ)*tau0))
    simpa only [sub_self] using hh
  have hc : Converges P fitt (t+(2/3 : ℝ)*tau0) := by
    have hh := small_add P _ _ he (ShrinkingProbabilityBounds.deterministic_small P _ hdlim)
    simpa only [Converges,sub_add_sub_cancel] using hh
  let X := fun n ω ↦ ((quadratic (m n) (s n)).transpose *ᵥ
      (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω)) ()/
      Real.sqrt (2*(Fintype.card (Obs (m n) (3*s n)) : ℝ))
  have hl n : HasLaw (X n) (gaussianReal 0 (Real.toNNReal t)) (P n) :=
    normalized_numerator_law (P n) (m n) (hm n) (s n) (hs n) l t ht.le u (tau n)
      (ε n) (hε n) (hmean n) (hcov n) (beta n)
  have hh := ScalarVarianceReplacement.gaussian_quotient_cdf P X fitt t _ ht hd hl hc
  intro η hη
  filter_upwards [hh η hη] with n hn
  intro x
  simpa only [X,div_div,mul_comm] using hn x
end OmittedSlopeFVariance
end ResidualProcesses

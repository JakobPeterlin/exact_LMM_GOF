import ResidualProcesses.OmittedSlopeNoiseConsistency
import ResidualProcesses.BoundaryComponentConsistency

/-! Actual global ML/REML fits under omitted slopes recover the original
intercept variances while the fitted noise targets an inflated moving value.
Both assertions follow from native sampling and actual matrix objectives. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ResidualProcesses
namespace OmittedSlopeComponentConsistency
open BalancedCrossedCounts BalancedCrossedGrowth RepeatedProfileDesign
open OmittedSlopeGeometry OmittedSlopeFactorSampling
open GaussianMatrixTransforms GaussianEigenspaceSampling OrthogonalBlockBasis
open PredictionMatrices LikelihoodPrediction StochasticBounds BalancedCrossedNoiseComparison
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [MeasurableSpace Ω]

/-- In the original omitted-slope model, every feasible global ML/REML fit
has the claimed moving pseudo-noise limit and consistent original intercept
variance components, including zero components. No likelihood score,
projected sampling law or component-consistency premise is imposed. -/
theorem consistency
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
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
    Small P (fun n ω ↦ fitt n ω-(t+(2/3 : ℝ)*tau n)) ∧
      ∀ r, Converges P (fun n ω ↦ BalancedCrossedLikelihood.variances (m n) (3*s n)
        (fitt n ω) (fitL n ω) r) (u r) := by
  let X := fun n ↦ within (m n) (3*s n) (profile (s n))
  let y := fun n ω ↦ BalancedFixedSpace.design (X n) *ᵥ beta n+ε n ω
  let v := fun n ↦ t+(2/3 : ℝ)*tau n
  let U := 1+∑ r, u r
  have hU : 0 < U := by have := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) ↦ hu r); dsimp only [U]; linarith
  have huU r : u r ≤ U := by
    have hh := Finset.single_le_sum (fun r (_ : r ∈ Finset.univ) ↦ hu r) (Finset.mem_univ r)
    dsimp only [U]
    linarith
  have hp n : 0 < 3*s n := by have := hs n; omega
  have hX n r := intercept_within (m n) (3*s n) (profile (s n)) (sum_profile (s n)) r
  have hXi n := design_injective (m n) (hm n) (3*s n) (hp n) (profile (s n))
    (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l
  have hvpos n : 0 < v n := ht.trans_le (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2/3) (htau n)))
  have hvK n : v n ≤ t+(2/3 : ℝ)*K := by dsimp only [v]; nlinarith [hupper n]
  have hnoise := OmittedSlopeNoiseConsistency.consistency P m hm s hs hmlim l t U ht hU (fun _ ↦ u)
    (fun _ ↦ hu) (fun _ ↦ huU) tau htau K hK hupper ε hmε hε hmean hcov beta fitt fitL hft hfeasible restricted
    (fun n ↦ (hfit n).mono (fun ω hω ↦ hω (v n)
      (fun r ↦ v n+groupSize (m n) (3*s n) r*u r) (hvpos n)
      (fun r ↦ le_add_of_nonneg_right (mul_nonneg (group_size_positive (m n) (hm n) (3*s n) (hp n) r).le (hu r)))))
  refine ⟨hnoise,?_⟩
  intro r
  let q := fun n ↦ groupSize (m n) (3*s n) r
  let Q := fun n ↦ BalancedCrossedFixedSpectrum.blocks (m n) (3*s n) (X n) (Sum.inr (Sum.inl r))
  let d := fun n ↦ dimension (Q n)
  let lam := fun n ↦ t+q n*u r
  let z := fun n ω ↦ standardized (Q n) (lam n) *ᵥ ε n ω
  have hq n : 0 < q n := group_size_positive (m n) (hm n) (3*s n) (hp n) r
  have hqlim : Tendsto q atTop atTop := group_size_growth m hm (fun n ↦ 3*s n) hp hmlim r
  have hnosize := BoundaryComponentConsistency.noise_over_size P fitt v q hq hqlim (t+(2/3 : ℝ)*K)
    (by positivity) (fun n ↦ by rw [abs_of_pos (hvpos n)]; exact hvK n) hnoise
  have hsamp n := factor_sampling (P n) (m n) (hm n) (3*s n) (hp n) (profile (s n))
    (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l r t ht u hu (tau n)
    (ε n) (hmε n) (hε n) (hmean n) (hcov n) (beta n)
  have hlaw n : IdentDistrib (z n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))) := (hsamp n).1
  have hS n ω : BalancedCrossedLikelihood.factorEnergy (m n) (3*s n) (X n) (y n ω) r=lam n*sqNorm (z n ω) := (hsamp n).2 ω
  have hd n : d n=m n r-1 := BalancedCrossedFixedSpectrum.factor_dimension (m n) (hm n) (3*s n) (hp n) (X n) r
  have hdlim : Tendsto d atTop atTop := by
    have he : d=(fun n ↦ m n r-1) := funext hd
    rw [he]
    exact BalancedOneLevelLikelihood.factor_degrees_growth (fun n ↦ m n r) (hmlim r)
  apply BoundaryComponentConsistency.consistency_eventually P d hdlim q hq hqlim t (u r) ht (hu r) z hlaw
    fitt (fun n ω ↦ fitL n ω r) (fun n ω ↦ (hft n ω).le) hnosize
  filter_upwards [(Filter.tendsto_atTop.1 (hmlim r)) 2] with n hn
  have hmn : 1 < m n r := by omega
  have hdpos : (0 : ℝ) < d n := by
    rw [hd]
    exact_mod_cast Nat.sub_pos_of_lt hmn
  filter_upwards [hfit n] with ω hω
  cases restricted
  · have hh := BalancedCrossedLikelihood.ml_coordinate_bounds (m n) (hm n) (3*s n) (hp n) l (X n) (hX n) (hXi n)
      (fitt n ω) (fitL n ω) (hft n ω) (hfeasible n ω) (y n ω)
      (fun lam hlam ↦ hω (fitt n ω) lam (hft n ω) hlam) r hmn
    rw [hS,← hd] at hh
    exact ⟨(le_max_right _ _).trans hh.1,hh.2⟩
  · have hh := BalancedCrossedLikelihood.reml_coordinate_value (m n) (hm n) (3*s n) (hp n) l (X n) (hX n)
      (fitt n ω) (fitL n ω) (hft n ω) (hfeasible n ω) (y n ω)
      (fun lam hlam ↦ hω (fitt n ω) lam (hft n ω) hlam) r hmn
    rw [hS,← hd] at hh
    refine ⟨?_,hh.le⟩
    rw [hh]
    apply le_trans _ (le_max_right _ _)
    apply div_le_div_of_nonneg_left _ hdpos (by linarith)
    exact mul_nonneg (add_nonneg ht.le (mul_nonneg (hq n).le (hu r))) (sqNorm_nonneg _)
end OmittedSlopeComponentConsistency
end ResidualProcesses

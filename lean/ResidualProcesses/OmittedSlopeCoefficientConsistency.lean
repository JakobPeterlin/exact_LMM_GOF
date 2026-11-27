import ResidualProcesses.OmittedSlopeCoefficientMoments
import ResidualProcesses.OmittedSlopeGrowth
import ResidualProcesses.LikelihoodPrediction

/-! Fixed-effect consistency in the original omitted-slope experiment.
It holds for every feasible fitted working covariance because GLS equals
OLS exactly. Sampling moments, not coefficient-consistency premises, drive
the probability conclusion; the slope variance may vary without a limit. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeCoefficientConsistency
open BalancedCrossedCounts BalancedCrossedGrowth RepeatedProfileDesign RepeatedProfileOLS
open OmittedSlopeGeometry OmittedSlopeCoefficientMoments GaussianMatrixTransforms
open LikelihoodPrediction StochasticBounds
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

/-- Exact native profile energy is kappa times the observation count. -/
theorem repeated_profile_energy (m : L → ℕ) (s : ℕ) :
    profileEnergy m (3*s) (profile s)=(2/3 : ℝ)*(Fintype.card (Obs m (3*s)) : ℝ) := by
  rw [profileEnergy,sum_profile_sq]
  simp only [Obs,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Both original coefficient variances vanish with the group counts,
without a relative-rate condition or a limit of the omitted variance. -/
theorem variance_limits
    (m : ℕ → L → ℕ) (hm : ∀ n r, 0 < m n r) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ r, Tendsto (fun n ↦ m n r) atTop atTop) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n)
    (K : ℝ) (hupper : ∀ n, tau n ≤ K) :
    ∀ f, Tendsto (fun n ↦ Sum.elim
      (fun _ : Unit ↦ t/(Fintype.card (Obs (m n) (3*s n)) : ℝ)+∑ r, u r/(m n r : ℝ))
      (fun _ : Unit ↦ t/profileEnergy (m n) (3*s n) (profile (s n))+tau n/(m n l : ℝ)) f)
      atTop (𝓝 0) := by
  have hp n : 0 < 3*s n := by have := hs n; omega
  have hn : Tendsto (fun n ↦ (Fintype.card (Obs (m n) (3*s n)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (observation_growth m hm (fun n ↦ 3*s n) hp l (hmlim l))
  have hN : Tendsto (fun n ↦ t/(Fintype.card (Obs (m n) (3*s n)) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hu : Tendsto (fun n ↦ ∑ r, u r/(m n r : ℝ)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,Function.comp_apply] using tendsto_finsetSum Finset.univ
      (fun r _ ↦ tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hmlim r)) (a := u r))
  have hx : Tendsto (fun n ↦ t/profileEnergy (m n) (3*s n) (profile (s n))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n ↦ (t/(2/3 : ℝ))/(Fintype.card (Obs (m n) (3*s n)) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
    simpa only [repeated_profile_energy,div_mul_eq_div_div] using hh
  have ht : Tendsto (fun n ↦ tau n/(m n l : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n ↦ K/(m n l : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hmlim l))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n ↦ div_nonneg (htau n) (Nat.cast_nonneg _))
      (fun n ↦ div_le_div_of_nonneg_right (hupper n) (Nat.cast_nonneg _))
  intro f
  rcases f with f | f
  · simpa only [Sum.elim_inl,zero_add] using hN.add hu
  · simpa only [Sum.elim_inr,zero_add] using hx.add ht

/-- Actual fixed-coefficient errors vanish in probability under the native
Gaussian omitted-slope covariance. The fitted covariance can be arbitrary
and data dependent, provided it is feasible. -/
theorem consistency
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n r, 0 < m n r) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ r, Tendsto (fun n ↦ m n r) atTop atTop) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n)
    (K : ℝ) (hupper : ∀ n, tau n ≤ K)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=trueCovariance (m n) (3*s n) (profile (s n)) l t u (tau n))
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r) :
    ∀ f, Small P (fun n ω ↦
      (GLSProjections.estimator (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))))
        (BalancedCrossedLikelihood.covariance (m n) (3*s n) (fitt n ω) (fitL n ω)) *ᵥ
        (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω)) f-beta n f) := by
  have hp n : 0 < 3*s n := by have := hs n; omega
  have hv := variance_limits m hm s hs hmlim l t u tau htau K hupper
  intro f
  let e := fun n ω ↦ (averages (m n) (3*s n) (profile (s n)) *ᵥ ε n ω) f
  have he n := sampling_moments (P n) (m n) (hm n) (3*s n) (hp n) (profile (s n))
    (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l t u (tau n)
    (ε n) (hε n) (hmean n) (hcov n) f
  have hsq : Small P (fun n ω ↦ (e n ω)^2) := by
    apply small_of_integral_abs P _ (fun n ↦ (he n).1)
    simp only [abs_pow,sq_abs]
    convert hv f using 1
    funext n
    exact (he n).2
  have hes : Small P e := small_of_square_bound P e _ hsq (fun n ↦ Eventually.of_forall (fun _ ↦ le_rfl))
  convert hes using 1
  funext n ω
  exact congrFun (fitted_error (m n) (hm n) (3*s n) (hp n) (profile (s n))
    (sum_profile (s n)) (repeated_energy_positive (s n) (hs n)) l
    (fitt n ω) (hft n ω) (fitL n ω) (hfeasible n ω) (beta n) (ε n ω)) f
end OmittedSlopeCoefficientConsistency
end ResidualProcesses

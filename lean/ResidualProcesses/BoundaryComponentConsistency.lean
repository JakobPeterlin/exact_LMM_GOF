import ResidualProcesses.BoundaryLikelihood
import ResidualProcesses.WeightedGaussianEnergy

/-! Component recovery from clipped likelihood coordinates when fitted noise
is bounded but need not converge to the true observation-noise variance.
This is the scalar step required under omitted-slope misspecification. -/
open MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
namespace ResidualProcesses
namespace BoundaryComponentConsistency
open StochasticBounds LikelihoodPrediction PredictionMatrices

/-- Subtracting the fitted noise from a clipped factor eigenvalue preserves
component consistency as the original group size grows. -/
theorem component_error_bound (d A t x r u : ℝ) (hd : 0 < d) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (hr : 0 < r) (hlo : d*A/(d+1) ≤ x) (hhi : x ≤ max t A) :
    |(x-t)/r-u| ≤ |A/r-u|+t/r+(A/r)/(d+1) := by
  have hupper : x ≤ t+A := hhi.trans (max_le (by linarith) (by linarith))
  have hid : d*A/(d+1)=A-A/(d+1) := by field_simp; ring
  rw [hid] at hlo
  have hlocal : |(x-t-A)/r| ≤ t/r+(A/r)/(d+1) := by
    rw [abs_div,abs_of_pos hr,abs_of_nonpos (by linarith : x-t-A ≤ 0)]
    have hh := div_le_div_of_nonneg_right (show -(x-t-A) ≤ t+A/(d+1) by linarith) hr.le
    convert hh using 1 <;> ring
  have hid2 : (x-t)/r-u=(x-t-A)/r+(A/r-u) := by ring
  rw [hid2]
  have hh := abs_add_le ((x-t-A)/r) (A/r-u)
  linarith

/-- Scalar coordinate bounds with actual Gaussian factor energy imply
absolute component consistency, including a zero true component. Unlike
relative-eigenvalue consistency this permits an inflated fitted noise. -/
theorem consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop atTop)
    (sigma u : ℝ) (hsigma : 0 < sigma) (hu : 0 ≤ u)
    (ξ : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ξ n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (t x : ℕ → Ω → ℝ) (ht : ∀ n ω, 0 ≤ t n ω)
    (hnoise : Small P (fun n ω ↦ t n ω/r n))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      (sigma+r n*u)*sqNorm (ξ n ω)/((d n : ℝ)+1) ≤ x n ω ∧
      x n ω ≤ max (t n ω) ((sigma+r n*u)*sqNorm (ξ n ω)/(d n : ℝ))) :
    Converges P (fun n ω ↦ (x n ω-t n ω)/r n) u := by
  let A := fun n ω ↦ (sigma+r n*u)*sqNorm (ξ n ω)/(d n : ℝ)
  have hnorm := WeightedGaussianEnergy.relative_energy P d hdlim ξ hlaw
  have hmean : Converges P (fun n _ ↦ sigma/r n+u) u := by
    apply ShrinkingProbabilityBounds.deterministic_small
    have hh := tendsto_const_nhds.div_atTop hrlim (a := sigma)
    simpa only [add_sub_cancel_right] using hh
  have haverage : Converges P (fun n ω ↦ A n ω/r n) u := by
    have hh := mul_converges P _ _ u 1 hmean hnorm
    unfold Converges at hh ⊢
    convert hh using 1
    funext n ω
    dsimp only [A]
    have hd' : (d n : ℝ)≠0 := by exact_mod_cast (hd n).ne'
    field_simp [(hr n).ne',hd']
    <;> ring
  have hsmall : Small P (fun n _ ↦ 1/((d n : ℝ)+1)) := by
    apply ShrinkingProbabilityBounds.deterministic_small
    exact tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hdlim))
  have hrem : Small P (fun n ω ↦ (A n ω/r n)/((d n : ℝ)+1)) := by
    have hh := small_mul_bounded P _ _ hsmall (bounded_of_converges P _ u haverage)
    convert hh using 1
    funext n ω
    ring
  have habs : Small P (fun n ω ↦ |A n ω/r n-u|) := by
    simpa only [Converges,StochasticBounds.Small,Real.norm_eq_abs,abs_abs] using haverage
  have htotal := small_add P _ _ (small_add P _ _ habs hnoise) hrem
  apply small_of_norm_le_ae P _ _ htotal
  intro n
  filter_upwards [hfit n] with ω hω
  have hA : 0 ≤ A n ω := div_nonneg (mul_nonneg (add_nonneg hsigma.le (mul_nonneg (hr n).le hu)) (sqNorm_nonneg _)) (Nat.cast_nonneg _)
  have hd' : (0 : ℝ) < d n := by exact_mod_cast hd n
  have hlo : (d n : ℝ)*A n ω/((d n : ℝ)+1) ≤ x n ω := by
    dsimp only [A]
    rw [mul_div_cancel₀ _ hd'.ne']
    exact hω.1
  have hh := component_error_bound (d n) (A n ω) (t n ω) (x n ω) (r n) u hd' hA (ht n ω) (hr n) hlo hω.2
  have hp : 0 ≤ |A n ω/r n-u|+t n ω/r n+(A n ω/r n)/((d n : ℝ)+1) :=
    add_nonneg (add_nonneg (abs_nonneg _) (div_nonneg (ht n ω) (hr n).le))
      (div_nonneg (div_nonneg hA (hr n).le) (by positivity))
  simpa only [Real.norm_eq_abs,abs_of_nonneg hp] using hh
/-- Bounded moving pseudo-noise and a vanishing estimation error imply
negligible fitted noise per growing original group size. -/
theorem noise_over_size {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (t : ℕ → Ω → ℝ) (v r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop atTop)
    (K : ℝ) (hK : 0 ≤ K) (hv : ∀ n, |v n| ≤ K)
    (hnoise : Small P (fun n ω ↦ t n ω-v n)) :
    Small P (fun n ω ↦ t n ω/r n) := by
  have hi : Converges P (fun n _ ↦ 1/r n) 0 := by
    apply ShrinkingProbabilityBounds.deterministic_small
    simpa only [sub_zero] using tendsto_const_nhds.div_atTop hrlim (a := (1 : ℝ))
  have he := small_mul_bounded P _ _ hnoise (bounded_of_converges P _ 0 hi)
  have hb : Small P (fun n _ ↦ K/r n) := by
    apply ShrinkingProbabilityBounds.deterministic_small
    exact tendsto_const_nhds.div_atTop hrlim
  have hvsmall : Small P (fun n _ ↦ v n/r n) := by
    apply small_of_norm_le P _ _ hb
    intro n ω
    simp only [Real.norm_eq_abs,abs_div,abs_of_pos (hr n),abs_of_nonneg hK]
    exact div_le_div_of_nonneg_right (hv n) (hr n).le
  have hh := small_add P _ _ he hvsmall
  convert hh using 1
  funext n ω
  ring

/-- Finite initial zero factor degrees do not restrict the component theorem. -/
theorem consistency_eventually {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ → ℕ) (hdlim : Tendsto d atTop atTop)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop atTop)
    (sigma u : ℝ) (hsigma : 0 < sigma) (hu : 0 ≤ u)
    (ξ : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ξ n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (t x : ℕ → Ω → ℝ) (ht : ∀ n ω, 0 ≤ t n ω)
    (hnoise : Small P (fun n ω ↦ t n ω/r n))
    (hfit : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n,
      (sigma+r n*u)*sqNorm (ξ n ω)/((d n : ℝ)+1) ≤ x n ω ∧
      x n ω ≤ max (t n ω) ((sigma+r n*u)*sqNorm (ξ n ω)/(d n : ℝ))) :
    Converges P (fun n ω ↦ (x n ω-t n ω)/r n) u := by
  have hev : ∀ᶠ n in atTop, 0 < d n ∧ ∀ᵐ ω ∂P n,
      (sigma+r n*u)*sqNorm (ξ n ω)/((d n : ℝ)+1) ≤ x n ω ∧
      x n ω ≤ max (t n ω) ((sigma+r n*u)*sqNorm (ξ n ω)/(d n : ℝ)) := by
    filter_upwards [(Filter.tendsto_atTop.1 hdlim) 1,hfit] with n hn hfitn
    exact ⟨hn,hfitn⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  apply (MLPrediction.small_shift_iff P _ N).mp
  exact consistency (fun n ↦ P (n+N)) (fun n ↦ d (n+N))
    (fun n ↦ (hN (n+N) (by omega)).1) (hdlim.comp (tendsto_add_atTop_nat N))
    (fun n ↦ r (n+N)) (fun n ↦ hr (n+N)) (hrlim.comp (tendsto_add_atTop_nat N))
    sigma u hsigma hu (fun n ↦ ξ (n+N)) (fun n ↦ hlaw (n+N))
    (fun n ↦ t (n+N)) (fun n ↦ x (n+N)) (fun n ↦ ht (n+N))
    ((MLPrediction.small_shift_iff P _ N).mpr hnoise) (fun n ↦ (hN (n+N) (by omega)).2)
end BoundaryComponentConsistency
end ResidualProcesses

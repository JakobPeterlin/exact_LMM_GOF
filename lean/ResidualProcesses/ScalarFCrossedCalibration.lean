import ResidualProcesses.ScalarFColumns
import ResidualProcesses.ScalarFLimits
import ResidualProcesses.OmittedSlopeFVariance

/-! Corollary `cor:crossed-F`, calibration part: the three-point crossed
design with fitted crossed random intercepts and fixed columns 1,x. The
actual fitted-grid F KS and root-CvM tests, and their symmetric minimum-p
rule over any finite collection of fixed, indicator and implemented
relative scales, have the exact plus-one rank level asymptotically, for
fixed or growing B, under global Gaussian ML or REML. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped MatrixOrder
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFCrossedCalibration
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry OmittedSlopeContrast
open GaussianMatrixTransforms BalancedCrossedNoiseComparison StochasticBounds LikelihoodPrediction
open OmittedSlopeFRankLaw RandomLMMKernels ScalarFRankLaw ScalarFLimits ScalarFColumns
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [MeasurableSpace Ω]

omit [DecidableEq L] [Nontrivial L] in
/-- Without an omitted slope the repeated-profile covariance is exactly the
crossed random-intercept covariance. -/
theorem crossed_covariance (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) (t : ℝ) (u : L → ℝ) :
    trueCovariance m rep x l t u 0=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups m rep) t u := by
  simp [trueCovariance]

/-- The law of the normalized fitted contrast converges uniformly in cdf to
the absolute standard normal reference law. -/
theorem contrast_cdf
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (m n) (3*s n)) t u)
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n)) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a lam, 0 < a → (∀ r, a ≤ lam r) →
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X a lam y) :
    let y := fun n ω ↦ BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |((P n).map (fun ω ↦ |contrast (m n) (s n) (fitt n ω) (y n ω)|)).real {z | z ≤ x}-
        refLaw.real {z | z ≤ x}| ≤ η := by
  intro y
  obtain ⟨l,-⟩ := exists_pair_ne L
  have hcov' n : covarianceMatrix (ε n) (P n)=trueCovariance (m n) (3*s n) (profile (s n)) l t u
      ((fun _ ↦ (0 : ℝ)) n) := by rw [hcov n,crossed_covariance]
  have hc := OmittedSlopeFVariance.actual_cdf P m hm s hs hmlim l t ht u hu (fun _ ↦ 0)
    (fun _ ↦ le_rfl) 0 le_rfl (fun _ ↦ le_rfl) 0 tendsto_const_nhds ε hmε hε hmean hcov'
    beta fitt fitL hft hfeasible restricted hfit
  have hone : Real.toNNReal (t/(t+(2/3 : ℝ)*0))=1 := by
    rw [mul_zero,add_zero,div_self ht.ne',Real.toNNReal_one]
  rw [hone] at hc
  intro η hη
  filter_upwards [hc η hη] with n hn
  intro x
  have hmX : Measurable (fun ω ↦ |contrast (m n) (s n) (fitt n ω) (y n ω)|) := by
    dsimp [contrast,y]
    fun_prop
  rw [show ((P n).map (fun ω ↦ |contrast (m n) (s n) (fitt n ω) (y n ω)|)).real {z | z ≤ x}=
      (P n).real {ω | |contrast (m n) (s n) (fitt n ω) (y n ω)| ≤ x} from
    ((hasLaw_map hmX.aemeasurable).measureReal_eq (p := fun z : ℝ ↦ z ≤ x) (by measurability)).symm]
  rw [show refLaw.real {z | z ≤ x}=(gaussianReal 0 1).real {z | |z| ≤ x} from
    ((hasLaw_map measurable_abs.aemeasurable).measureReal_eq (p := fun z : ℝ ↦ z ≤ x)
      (by measurability)).symm]
  simpa only [contrast,y] using hn x

/-- Native exact-rank transport: the actual fitted F rejection probability
equals the scalar experiment, for every n. -/
theorem actual_scalar {J : Type*} [Fintype J] [Nonempty J]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (m n) (3*s n)) t u)
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n)) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j)
    (n B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    let y := fun n ω ↦ BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω
    ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs (m n) (3*s n))))).real
      {z | fittedRank (m n) (s n) (fitt n z.1) (fitL n z.1) useCvM (useIndicator n z.1)
        (scale n z.1) (y n z.1) B z.2 ≤ k}=
    (((P n).map (fun ω ↦ |contrast (m n) (s n) (fitt n ω) (y n ω)|)).prod
      (Measure.pi (fun _ : Fin B ↦ refLaw))).real (SingleRankReplacement.rejection B k) := by
  intro y
  obtain ⟨l,-⟩ := exists_pair_ne L
  have hcov' : covarianceMatrix (ε n) (P n)=trueCovariance (m n) (3*s n) (profile (s n)) l t u 0 := by
    rw [hcov n,crossed_covariance]
  have hslope := OmittedSlopeFittedSlope.nonzero_ae (P n) (m n) (hm n) (s n) (hs n) l t ht u 0 le_rfl
    (ε n) (hε n) (hmean n) hcov' (beta n) (fitt n) (fitL n) (hft n) (hfeasible n)
  exact ScalarFRankLaw.probability (P n) (m n) (hm n) (s n) (hs n) l (y n)
    ((hε n).aemeasurable.const_add _) (fitt n) (hmfit n) (fitL n) (hft n) (hfeasible n)
    hslope useCvM (useIndicator n) (scale n) (hscale n) B k hk hkB

/-- Arbitrary reference counts and interior cutoffs: the actual rejection
probability is k/(B+1)+o(1), with no rate relating B to the sample size. -/
theorem rejection_approx {J : Type*} [Fintype J] [Nonempty J]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (m n) (3*s n)) t u)
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n)) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a lam, 0 < a → (∀ r, a ≤ lam r) →
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X a lam y)
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j)
    (B k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (hkB : ∀ n, k n ≤ B n) :
    let y := fun n ω ↦ BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω
    Tendsto (fun n ↦
      ((P n).prod (Measure.pi (fun _ : Fin (B n) ↦ standardNormalLaw (Obs (m n) (3*s n))))).real
        {z | fittedRank (m n) (s n) (fitt n z.1) (fitL n z.1) useCvM (useIndicator n z.1)
          (scale n z.1) (y n z.1) (B n) z.2 ≤ k n}-(k n : ℝ)/(B n+1 : ℕ)) atTop (𝓝 0) := by
  intro y
  have hc := contrast_cdf P m hm s hs hmlim t ht u hu ε hmε hε hmean hcov beta fitt hmfit fitL
    hft hfeasible restricted hfit
  have hcal := ScalarFLimits.calibration
    (fun n ↦ (P n).map (fun ω ↦ |contrast (m n) (s n) (fitt n ω) (y n ω)|)) B k hk hkB hc
  apply hcal.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [actual_scalar P m hm s hs t ht u ε hε hmean hcov beta fitt hmfit fitL hft hfeasible
    useCvM useIndicator scale hscale n (B n) (k n) (hk n) (hkB n)]

/-- Fixed B: the asymptotic rejection probability is floor(alpha(B+1))/(B+1),
including the never-rejecting case floor(alpha(B+1))=0. -/
theorem fixed_level {J : Type*} [Fintype J] [Nonempty J]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (m n) (3*s n)) t u)
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n)) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a lam, 0 < a → (∀ r, a ≤ lam r) →
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X a lam y)
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j)
    (B : ℕ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    let y := fun n ω ↦ BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω
    Tendsto (fun n ↦
      ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs (m n) (3*s n))))).real
        {z | fittedRank (m n) (s n) (fitt n z.1) (fitL n z.1) useCvM (useIndicator n z.1)
          (scale n z.1) (y n z.1) B z.2 ≤ ⌊α*(B+1 : ℕ)⌋₊})
      atTop (𝓝 ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ))) := by
  intro y
  by_cases hk : ⌊α*(B+1 : ℕ)⌋₊=0
  · rw [hk]
    simp only [Nat.cast_zero,zero_div]
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    exact (ScalarFRankLaw.zero_cutoff (P n) (m n) (s n) (y n) (fitt n) (fitL n) useCvM
      (useIndicator n) (scale n) B).symm
  · have hkB : ⌊α*(B+1 : ℕ)⌋₊ ≤ B := by
      have hlt : α*(B+1 : ℕ) < (B+1 : ℕ) := by
        have hp : (0 : ℝ)<(B+1 : ℕ) := by positivity
        nlinarith
      have := (Nat.floor_lt (by positivity)).mpr hlt
      omega
    have h := rejection_approx P m hm s hs hmlim t ht u hu ε hmε hε hmean hcov beta fitt hmfit
      fitL hft hfeasible restricted hfit useCvM useIndicator scale hscale
      (fun _ ↦ B) (fun _ ↦ ⌊α*(B+1 : ℕ)⌋₊) (fun _ ↦ Nat.pos_of_ne_zero hk) (fun _ ↦ hkB)
    have hh := h.add_const ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ))
    simpa only [sub_add_cancel,zero_add] using hh

/-- Growing B at any rate: the asymptotic rejection probability is alpha. -/
theorem growing_level {J : Type*} [Fintype J] [Nonempty J]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (m n) (3*s n)) t u)
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n)) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a lam, 0 < a → (∀ r, a ≤ lam r) →
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X a lam y)
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    let y := fun n ω ↦ BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω
    Tendsto (fun n ↦
      ((P n).prod (Measure.pi (fun _ : Fin (B n) ↦ standardNormalLaw (Obs (m n) (3*s n))))).real
        {z | fittedRank (m n) (s n) (fitt n z.1) (fitL n z.1) useCvM (useIndicator n z.1)
          (scale n z.1) (y n z.1) (B n) z.2 ≤ ⌊α*(B n+1 : ℕ)⌋₊}) atTop (𝓝 α) := by
  intro y
  have hc := contrast_cdf P m hm s hs hmlim t ht u hu ε hmε hε hmean hcov beta fitt hmfit fitL
    hft hfeasible restricted hfit
  have hcal := ScalarFLimits.calibration_growing
    (fun n ↦ (P n).map (fun ω ↦ |contrast (m n) (s n) (fitt n ω) (y n ω)|)) hc B hB α hα hα1
  apply hcal.congr'
  filter_upwards [RankRounding.eventually_interior B hB α hα hα1] with n hn
  rw [actual_scalar P m hm s hs t ht u ε hε hmean hcov beta fitt hmfit fitL hft hfeasible
    useCvM useIndicator scale hscale n (B n) _ hn.1 hn.2]

/-! ### The paper's retained column types

Each column is a fixed positive scale, the closed indicator, or an
implemented relative scale c/I with I the fitted F ordering's implemented
central range and its indicator fallback. Positivity is automatic. -/

/-- Column flags at the actual fitted coefficients. -/
noncomputable def columnFlags {J : Type*} (col : J → Column) (m : L → ℕ) (s : ℕ) (t : ℝ)
    (lam : L → ℝ) (y : Obs m (3*s) → ℝ) : J → Bool := fun j ↦
  (col j).flag (interval m s (coefficients m s t lam y (Sum.inl ()))
    (coefficients m s t lam y (Sum.inr ())))

/-- Column scales at the actual fitted coefficients. -/
noncomputable def columnScales {J : Type*} (col : J → Column) (m : L → ℕ) (s : ℕ) (t : ℝ)
    (lam : L → ℝ) (y : Obs m (3*s) → ℝ) : J → ℝ := fun j ↦
  (col j).scale (interval m s (coefficients m s t lam y (Sum.inl ()))
    (coefficients m s t lam y (Sum.inr ())))

/-- Corollary `cor:crossed-F`, fixed B, for the paper's columns. -/
theorem columns_fixed_level {J : Type*} [Fintype J] [Nonempty J]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (m n) (3*s n)) t u)
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n)) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a lam, 0 < a → (∀ r, a ≤ lam r) →
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X a lam y)
    (useCvM : Bool) (col : J → Column) (hcol : ∀ j, (col j).Valid)
    (B : ℕ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    let y := fun n ω ↦ BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω
    Tendsto (fun n ↦
      ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs (m n) (3*s n))))).real
        {z | fittedRank (m n) (s n) (fitt n z.1) (fitL n z.1) useCvM
          (columnFlags col (m n) (s n) (fitt n z.1) (fitL n z.1) (y n z.1))
          (columnScales col (m n) (s n) (fitt n z.1) (fitL n z.1) (y n z.1))
          (y n z.1) B z.2 ≤ ⌊α*(B+1 : ℕ)⌋₊})
      atTop (𝓝 ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ))) := by
  intro y
  exact fixed_level P m hm s hs hmlim t ht u hu ε hmε hε hmean hcov beta fitt hmfit fitL hft
    hfeasible restricted hfit useCvM
    (fun n ω ↦ columnFlags col (m n) (s n) (fitt n ω) (fitL n ω) (y n ω))
    (fun n ω ↦ columnScales col (m n) (s n) (fitt n ω) (fitL n ω) (y n ω))
    (fun n ↦ Eventually.of_forall (fun ω j ↦ (col j).scale_pos (hcol j) _)) B α hα hα1

/-- Corollary `cor:crossed-F`, growing B, for the paper's columns. -/
theorem columns_growing_level {J : Type*} [Fintype J] [Nonempty J]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=
      BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (m n) (3*s n)) t u)
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n)) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a lam, 0 < a → (∀ r, a ≤ lam r) →
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X a lam y)
    (useCvM : Bool) (col : J → Column) (hcol : ∀ j, (col j).Valid)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    let y := fun n ω ↦ BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω
    Tendsto (fun n ↦
      ((P n).prod (Measure.pi (fun _ : Fin (B n) ↦ standardNormalLaw (Obs (m n) (3*s n))))).real
        {z | fittedRank (m n) (s n) (fitt n z.1) (fitL n z.1) useCvM
          (columnFlags col (m n) (s n) (fitt n z.1) (fitL n z.1) (y n z.1))
          (columnScales col (m n) (s n) (fitt n z.1) (fitL n z.1) (y n z.1))
          (y n z.1) (B n) z.2 ≤ ⌊α*(B n+1 : ℕ)⌋₊}) atTop (𝓝 α) := by
  intro y
  exact growing_level P m hm s hs hmlim t ht u hu ε hmε hε hmean hcov beta fitt hmfit fitL hft
    hfeasible restricted hfit useCvM
    (fun n ω ↦ columnFlags col (m n) (s n) (fitt n ω) (fitL n ω) (y n ω))
    (fun n ω ↦ columnScales col (m n) (s n) (fitt n ω) (fitL n ω) (y n ω))
    (fun n ↦ Eventually.of_forall (fun ω j ↦ (col j).scale_pos (hcol j) _)) B hB α hα hα1

end ScalarFCrossedCalibration
end ResidualProcesses

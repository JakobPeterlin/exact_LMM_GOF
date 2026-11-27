import ResidualProcesses.ScalarFOCFit
import ResidualProcesses.ScalarFLimits
import ResidualProcesses.ScalarFProcessLimit
import ResidualProcesses.ScalarFCrossedCalibration

/-! Theorem `thm:omitted-crossed-power`, F assertions under (OC): the exact
scalar rank identity for every positive fitted scale (fixed, indicator,
implemented relative; KS/root-CvM; symmetric minimum-p; beta = 0 allowed),
consistency for fixed tau^2 > 0 (fixed B at levels ≥ 1/(B+1), and B → ∞),
the local limit Z_n ⇝ N(0,1+c) when m tau_n^2/sigma^2 → c, the growing-B
power (LP) and the fixed-B binomial power formula. The Cholesky variant F_C
is treated in `CholeskyWhiteningScalarF`, which proves that its fitted ranks
equal these F ranks in this design. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped MatrixOrder NNReal
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFOCPower
open BalancedCrossedCounts RepeatedProfileDesign ScalarFOCGeometry ScalarFOCSampling ScalarFOCFit
open GaussianMatrixTransforms StochasticBounds LikelihoodPrediction OmittedSlopeContrast
open OmittedSlopeFRankLaw RandomLMMKernels ScalarFRankLaw ScalarFLimits ScalarFColumns
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Scalar Slutsky step for the signed contrast -/

/-- If X_n is exactly standard normal and c_n → c₀ in probability (with
arbitrary dependence), then c_n X_n ⇝ c₀ G. -/
theorem scalar_limit (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X c : ℕ → Ω → ℝ) (c₀ : ℝ)
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) (P n)) (hmc : ∀ n, AEMeasurable (c n) (P n))
    (hc : Converges P c c₀) :
    TendstoInDistribution (fun n ω ↦ c n ω*X n ω) atTop (fun z ↦ c₀*z) P (gaussianReal 0 1) := by
  have hmW n : AEMeasurable (fun ω ↦ c n ω*X n ω) (P n) := (hmc n).mul (hX n).aemeasurable
  have hmZ : AEMeasurable (fun z : ℝ ↦ c₀*z) (gaussianReal 0 1) := (measurable_const_mul c₀).aemeasurable
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmW hmZ).mpr
  intro f
  let g : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun p ↦ f (p.2.1*p.1)
  have hgc : Continuous g := by fun_prop
  have hgm : Measurable g := hgc.measurable
  have hgb p : |g p| ≤ ‖f‖ := by
    have := f.norm_coe_le_norm (p.2.1*p.1)
    rwa [Real.norm_eq_abs] at this
  let θ : ℝ × ℝ × ℝ := (c₀,0,0)
  let θn := fun n ω ↦ ((c n ω,0,0) : ℝ × ℝ × ℝ)
  have hθn : Small P (fun n ω ↦ θn n ω-θ) := by
    apply small_of_norm_le P _ _ hc
    intro n ω
    simp [θn,θ,Prod.norm_def]
  have hsd := ScalarFProcessLimit.small_difference P g θ 1 one_pos hgc.continuousOn X (fun _ _ ↦ 1) θn
    (ScalarVarianceReplacement.same_law_bounded P X _ hX)
    (ShrinkingProbabilityBounds.deterministic_small P _ (by simp)) hθn
  have hmθ n : AEMeasurable (θn n) (P n) :=
    (hmc n).prodMk (aemeasurable_const.prodMk aemeasurable_const)
  have hint := ScalarFProcessLimit.integral_tendsto_of_small P
    (fun n ω ↦ g ((fun _ _ ↦ (1 : ℝ)) n ω*X n ω,θn n ω)-g (X n ω,θ))
    (fun n ↦ ((hgm.comp_aemeasurable ((aemeasurable_const.mul (hX n).aemeasurable).prodMk (hmθ n))).sub
      (hgm.comp_aemeasurable ((hX n).aemeasurable.prodMk aemeasurable_const))).aestronglyMeasurable)
    (2*‖f‖) (by positivity)
    (fun n ω ↦ (abs_sub _ _).trans (by linarith [hgb (1*X n ω,θn n ω),hgb (X n ω,θ)])) hsd
  have hlaw n : (∫ ω, g (X n ω,θ) ∂P n)=∫ z, f (c₀*z) ∂gaussianReal 0 1 := by
    have h := (hX n).integral_comp (f := fun z ↦ g (z,θ))
      (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    simpa only [Function.comp_def,g,θ] using h
  have hbi n : Integrable (fun ω ↦ g (1*X n ω,θn n ω)) (P n) :=
    (integrable_const ‖f‖).mono' (hgm.comp_aemeasurable
      ((aemeasurable_const.mul (hX n).aemeasurable).prodMk (hmθ n))).aestronglyMeasurable
      (Eventually.of_forall (fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb _))
  have hbi' n : Integrable (fun ω ↦ g (X n ω,θ)) (P n) :=
    (integrable_const ‖f‖).mono' (hgm.comp_aemeasurable
      ((hX n).aemeasurable.prodMk aemeasurable_const)).aestronglyMeasurable
      (Eventually.of_forall (fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb _))
  have hh := hint.add_const (∫ z, f (c₀*z) ∂gaussianReal 0 1)
  rw [zero_add] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [integral_sub (hbi n) (hbi' n),hlaw n]
  simp only [g,θn,one_mul]
  ring

/-- Reformulation of the limit law: c₀ G has law N(0, c₀²). -/
theorem limit_law (c₀ : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ c₀*z)=gaussianReal 0 (Real.toNNReal (c₀^2)) := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.coe_injective
  simp [Real.coe_toNNReal _ (sq_nonneg c₀)]

/-! ### Model inputs -/

variable (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]

/-- The normalized contrast in (OC) is the numerator X_n/√(2N), which is
N(0,t+m tau_n), divided by the square root of the fitted noise. -/
theorem contrast_eq (m s : ℕ) (fitt : ℝ) (y : OObs m s → ℝ) :
    contrast (rows m) s fitt y=
      (((quadratic (rows m) s).transpose *ᵥ y) ()/Real.sqrt (2*(Fintype.card (OObs m s) : ℝ)))/
        Real.sqrt fitt := by
  unfold contrast
  rw [div_div,mul_comm (Real.sqrt fitt)]

/-- Exact rank identity (assertion of the theorem): almost surely, for every
reference count and every set of reference draws, the actual fitted F
scale-selection rank equals the rank of |Z_n| among |Z_b|. -/
theorem rank_identity {J : Type*} [Fintype J] [Nonempty J]
    (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (t u tau : ℝ) (ht : 0 < t) (htau : 0 ≤ tau)
    (e : Ω → OObs m s → ℝ) (he : HasGaussianLaw e Q) (hmean : ∀ i, (∫ ω, e ω i ∂Q)=0)
    (hcov : covarianceMatrix e Q=ocCovariance m s t u tau) (β : Unit ⊕ Unit → ℝ)
    (fitt fitL : Ω → ℝ) (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω, fitt ω ≤ fitL ω)
    (useCvM : Bool) (useIndicator : Ω → J → Bool) (scale : Ω → J → ℝ)
    (hscale : ∀ᵐ ω ∂Q, ∀ j, 0 < scale ω j) :
    ∀ᵐ ω ∂Q, ∀ (B : ℕ) (ξ : Fin B → OObs m s → ℝ),
      fittedRank (rows m) s (fitt ω) (fun _ ↦ fitL ω) useCvM (useIndicator ω) (scale ω)
        (design m s *ᵥ β+e ω) B ξ=
      DataDrivenRanks.rank (fun b : Fin (B+1) ↦ -|(Fin.cons (contrast (rows m) s (fitt ω)
        (design m s *ᵥ β+e ω)) (fun b : Fin B ↦ reference (rows m) s (ξ b)) : Fin (B+1) → ℝ) b|) 0 :=
  ScalarFRankLaw.rank_ae Q (rows m) (fun _ ↦ hm) s hs () (fun ω ↦ design m s *ᵥ β+e ω) fitt
    (fun ω _ ↦ fitL ω) hft (fun ω _ ↦ hfeasible ω)
    (slope_nonzero m s hm hs Q t u tau ht htau e he hmean hcov β fitt fitL hft hfeasible)
    useCvM useIndicator scale hscale

/-- Exact rejection probability of the actual fitted F test as the scalar
rank experiment with the law of |Z_n|. -/
theorem actual_scalar {J : Type*} [Fintype J] [Nonempty J]
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (t u : ℝ) (ht : 0 < t) (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n)
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ)
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n))
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j) (n B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (OObs (m n) (s n))))).real
      {z | fittedRank (rows (m n)) (s n) (fitt n z.1) (fun _ ↦ fitL n z.1) useCvM (useIndicator n z.1)
        (scale n z.1) (design (m n) (s n) *ᵥ β n+e n z.1) B z.2 ≤ k}=
    (((P n).map (fun ω ↦ |contrast (rows (m n)) (s n) (fitt n ω) (design (m n) (s n) *ᵥ β n+e n ω)|)).prod
      (Measure.pi (fun _ : Fin B ↦ refLaw))).real (SingleRankReplacement.rejection B k) :=
  ScalarFRankLaw.probability (P n) (rows (m n)) (fun _ ↦ hm n) (s n) (hs n) ()
    (fun ω ↦ design (m n) (s n) *ᵥ β n+e n ω) ((he n).aemeasurable.const_add _) (fitt n) (hmfit n)
    (fun ω _ ↦ fitL n ω) (hft n) (fun ω _ ↦ hfeasible n ω)
    (slope_nonzero (m n) (s n) (hm n) (hs n) (P n) t u (tau n) ht (htau n) (e n) (he n) (hmean n)
      (hcov n) (β n) (fitt n) (fitL n) (hft n) (hfeasible n))
    useCvM (useIndicator n) (scale n) (hscale n) B k hk hkB

/-! ### The scalar law of |Z_n| -/

/-- Measurability of the normalized contrast. -/
theorem contrast_measurable (m s : ℕ) (β : Unit ⊕ Unit → ℝ) (e : Ω → OObs m s → ℝ)
    (Q : Measure Ω) (he : AEMeasurable e Q) (fitt : Ω → ℝ) (hmfit : Measurable fitt) :
    AEMeasurable (fun ω ↦ |contrast (rows m) s (fitt ω) (design m s *ᵥ β+e ω)|) Q := by
  have hy : AEMeasurable (fun ω ↦ design m s *ᵥ β+e ω) Q := he.const_add _
  dsimp [contrast]
  fun_prop

/-- The cdf of the law of |Z_n| is the probability of the event. -/
theorem law_cdf (m s : ℕ) (β : Unit ⊕ Unit → ℝ) (e : Ω → OObs m s → ℝ)
    (Q : Measure Ω) (he : AEMeasurable e Q) (fitt : Ω → ℝ) (hmfit : Measurable fitt) (x : ℝ) :
    (Q.map (fun ω ↦ |contrast (rows m) s (fitt ω) (design m s *ᵥ β+e ω)|)).real {z | z ≤ x}=
      Q.real {ω | |contrast (rows m) s (fitt ω) (design m s *ᵥ β+e ω)| ≤ x} :=
  ((hasLaw_map (contrast_measurable m s β e Q he fitt hmfit)).measureReal_eq
    (p := fun z : ℝ ↦ z ≤ x) (by measurability)).symm

/-- Local alternatives m tau_n/sigma^2 → c: the absolute normalized contrast
has the limiting absolute N(0,1+c) cdf, uniformly. -/
theorem local_cdf
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (c : ℝ) (hc : 0 ≤ c) (hloc : Tendsto (fun n ↦ (m n : ℝ)*tau n/t) atTop (𝓝 c))
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n))
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |((P n).map (fun ω ↦ |contrast (rows (m n)) (s n) (fitt n ω)
          (design (m n) (s n) *ᵥ β n+e n ω)|)).real {z | z ≤ x}-
        ((gaussianReal 0 (Real.toNNReal (1+c))).map abs).real {z | z ≤ x}| ≤ η := by
  have hlim := estimator_limits P m s hm hs hmlim hslim t u ht hu tau htau K hK hupper e hme he hmean
    hcov β fitt fitL hft hfeasible restricted hfit
  -- tau_n → 0
  have htau0 : Tendsto tau atTop (𝓝 0) := by
    have hm' : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hmlim
    have h := (hloc.const_mul t).div_atTop hm'
    refine h.congr' ?_
    filter_upwards [hm'.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
  have hfitt : Converges P fitt t := by
    have h := small_add P _ _ hlim.1 (ShrinkingProbabilityBounds.deterministic_small P _ htau0)
    have heq : (fun n ω ↦ fitt n ω-t)=(fun n ω ↦ (fitt n ω-(t+tau n))+tau n) := by
      funext n ω; ring
    unfold Converges
    rw [heq]
    exact h
  let X := fun n ω ↦ ((quadratic (rows (m n)) (s n)).transpose *ᵥ (design (m n) (s n) *ᵥ β n+e n ω)) ()/
    Real.sqrt (2*(Fintype.card (OObs (m n) (s n)) : ℝ))
  have hX n : HasLaw (X n) (gaussianReal 0 (Real.toNNReal (t+m n*tau n))) (P n) :=
    numerator_law (m n) (s n) (hm n) (hs n) (P n) t u (tau n) ht.le (htau n) (e n) (he n) (hmean n)
      (hcov n) (β n)
  have hv n : 0 < t+(m n : ℝ)*tau n := by have := htau n; positivity
  have hvlim : Tendsto (fun n ↦ t+(m n : ℝ)*tau n) atTop (𝓝 (t*(1+c))) := by
    have h := (hloc.const_mul t).const_add t
    refine (h.congr (fun n ↦ ?_)).trans (by rw [mul_add,mul_one])
    field_simp
  have hq := ScalarFLimits.varying_quotient_cdf P X fitt (fun n ↦ t+(m n : ℝ)*tau n) hv (t*(1+c)) t
    (by positivity) ht hvlim hX hfitt
  have hratio : Real.toNNReal (t*(1+c)/t)=Real.toNNReal (1+c) := by
    rw [mul_div_cancel_left₀ _ ht.ne']
  rw [hratio] at hq
  intro η hη
  filter_upwards [hq η hη] with n hn
  intro x
  rw [law_cdf (m n) (s n) (β n) (e n) (P n) (he n).aemeasurable (fitt n) (hmfit n) x]
  rw [show ((gaussianReal 0 (Real.toNNReal (1+c))).map abs).real {z | z ≤ x}=
      (gaussianReal 0 (Real.toNNReal (1+c))).real {z | |z| ≤ x} from
    ((hasLaw_map measurable_abs.aemeasurable).measureReal_eq (p := fun z : ℝ ↦ z ≤ x)
      (by measurability)).symm]
  have he' : {ω | |contrast (rows (m n)) (s n) (fitt n ω) (design (m n) (s n) *ᵥ β n+e n ω)| ≤ x}=
      {ω | |X n ω/Real.sqrt (fitt n ω)| ≤ x} := by
    ext ω
    simp only [Set.mem_ofPred_eq,X,contrast_eq]
  rw [he']
  exact hn x

/-- Change of the limit space in convergence in distribution, for equal
limit laws. -/
theorem tendstoInDistribution_of_map_eq {E Ω₁ Ω₂ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {X : ℕ → Ω → E} {Z : Ω₁ → E} {W : Ω₂ → E} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : TendstoInDistribution X atTop Z P μ₁) (hW : AEMeasurable W μ₂)
    (heq : μ₁.map Z=μ₂.map W) : TendstoInDistribution X atTop W P μ₂ where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hW
  tendsto := by
    have h2 := h.tendsto
    have he : (⟨μ₁.map Z,inferInstance⟩ : ProbabilityMeasure E)=⟨μ₂.map W,inferInstance⟩ :=
      Subtype.ext heq
    rwa [he] at h2

/-- Theorem `thm:omitted-crossed-power`: Z_n ⇝ N(0,1+c) under the local
alternatives m tau_n^2/sigma^2 → c, without independence of numerator and
fitted scale. -/
theorem local_limit
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (c : ℝ) (hc : 0 ≤ c) (hloc : Tendsto (fun n ↦ (m n : ℝ)*tau n/t) atTop (𝓝 c))
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n))
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω)) :
    TendstoInDistribution (fun n ω ↦ contrast (rows (m n)) (s n) (fitt n ω)
      (design (m n) (s n) *ᵥ β n+e n ω)) atTop id P (gaussianReal 0 (Real.toNNReal (1+c))) := by
  have hlim := estimator_limits P m s hm hs hmlim hslim t u ht hu tau htau K hK hupper e hme he hmean
    hcov β fitt fitL hft hfeasible restricted hfit
  have htau0 : Tendsto tau atTop (𝓝 0) := by
    have hm' : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hmlim
    have h := (hloc.const_mul t).div_atTop hm'
    refine h.congr' ?_
    filter_upwards [hm'.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
  have hfitt : Converges P fitt t := by
    have h := small_add P _ _ hlim.1 (ShrinkingProbabilityBounds.deterministic_small P _ htau0)
    have heq : (fun n ω ↦ fitt n ω-t)=(fun n ω ↦ (fitt n ω-(t+tau n))+tau n) := by
      funext n ω; ring
    unfold Converges
    rw [heq]
    exact h
  let v := fun n ↦ t+(m n : ℝ)*tau n
  have hv n : 0 < v n := by have := htau n; dsimp only [v]; positivity
  let X := fun n ω ↦ ((quadratic (rows (m n)) (s n)).transpose *ᵥ (design (m n) (s n) *ᵥ β n+e n ω)) ()/
    Real.sqrt (2*(Fintype.card (OObs (m n) (s n)) : ℝ))
  have hX n : HasLaw (X n) (gaussianReal 0 (Real.toNNReal (v n))) (P n) :=
    numerator_law (m n) (s n) (hm n) (hs n) (P n) t u (tau n) ht.le (htau n) (e n) (he n) (hmean n)
      (hcov n) (β n)
  let G := fun n ω ↦ X n ω/Real.sqrt (v n)
  have hG n : HasLaw (G n) (gaussianReal 0 1) (P n) := by
    have h := gaussianReal_div_const (hX n) (Real.sqrt (v n))
    have hvv : Real.toNNReal (v n)/NNReal.mk ((Real.sqrt (v n))^2) (sq_nonneg _)=1 := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_div,Real.coe_toNNReal _ (hv n).le,NNReal.coe_mk,Real.sq_sqrt (hv n).le,
        div_self (hv n).ne',NNReal.coe_one]
    rwa [hvv,zero_div] at h
  have hvlim : Tendsto v atTop (𝓝 (t*(1+c))) := by
    have h := (hloc.const_mul t).const_add t
    refine (h.congr (fun n ↦ ?_)).trans (by rw [mul_add,mul_one])
    dsimp only [v]
    field_simp
  let cn := fun n ω ↦ Real.sqrt (v n)/Real.sqrt (fitt n ω)
  have hcn : Converges P cn (Real.sqrt (1+c)) := by
    have hpair := mul_converges P (fun n _ ↦ Real.sqrt (v n)) (fun n ω ↦ (Real.sqrt (fitt n ω))⁻¹)
      (Real.sqrt (t*(1+c))) (Real.sqrt t)⁻¹
      (ShrinkingProbabilityBounds.deterministic_small P _ (by
        have := (Real.continuous_sqrt.tendsto _).comp hvlim
        have h2 := this.sub (tendsto_const_nhds (x := Real.sqrt (t*(1+c))))
        rwa [sub_self] at h2))
      (continuous_transfer P fitt t hfitt (fun x ↦ (Real.sqrt x)⁻¹)
        (Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr ht).ne'))
    have hval : Real.sqrt (t*(1+c))*(Real.sqrt t)⁻¹=Real.sqrt (1+c) := by
      rw [Real.sqrt_mul ht.le,mul_comm,← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne',one_mul]
    rw [hval] at hpair
    simpa only [cn,div_eq_mul_inv] using hpair
  have hmcn n : AEMeasurable (cn n) (P n) := by
    dsimp only [cn]
    exact ((hmfit n).sqrt.const_div _).aemeasurable
  have hsl := scalar_limit P G cn (Real.sqrt (1+c)) hG hmcn hcn
  have hsl' : TendstoInDistribution (fun n ω ↦ contrast (rows (m n)) (s n) (fitt n ω)
      (design (m n) (s n) *ᵥ β n+e n ω)) atTop (fun z ↦ Real.sqrt (1+c)*z) P (gaussianReal 0 1) := by
    apply hsl.congr (fun n ↦ Eventually.of_forall (fun ω ↦ ?_)) (ae_eq_refl _)
    dsimp only [cn,G,X]
    rw [contrast_eq]
    have h1 := (Real.sqrt_pos.mpr (hv n)).ne'
    have h2 := (Real.sqrt_pos.mpr (hft n ω)).ne'
    field_simp
  apply tendstoInDistribution_of_map_eq P hsl' aemeasurable_id
  rw [limit_law,Measure.map_id,Real.sq_sqrt (by linarith)]

/-- Fixed tau^2 > 0: the absolute normalized contrast diverges in probability. -/
theorem divergence
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n))
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω))
    (htaupos : ∀ n, tau n=tau 0) (htau0 : 0 < tau 0) :
    ∀ L : ℝ, Tendsto (fun n ↦ ((P n).map (fun ω ↦ |contrast (rows (m n)) (s n) (fitt n ω)
      (design (m n) (s n) *ᵥ β n+e n ω)|)).real {x | x ≤ L}) atTop (𝓝 0) := by
  intro L
  have hlim := estimator_limits P m s hm hs hmlim hslim t u ht hu tau htau K hK hupper e hme he hmean
    hcov β fitt fitL hft hfeasible restricted hfit
  let d := t+tau 0
  have hd : 0 < d := by dsimp only [d]; linarith
  have hfitt : Converges P fitt d := by
    have h := hlim.1
    simpa only [Converges,htaupos] using h
  let X := fun n ω ↦ ((quadratic (rows (m n)) (s n)).transpose *ᵥ (design (m n) (s n) *ᵥ β n+e n ω)) ()/
    Real.sqrt (2*(Fintype.card (OObs (m n) (s n)) : ℝ))
  let v := fun n ↦ t+(m n : ℝ)*tau n
  have hv n : 0 < v n := by have := htau n; dsimp only [v]; positivity
  have hX n : HasLaw (X n) (gaussianReal 0 (Real.toNNReal (v n))) (P n) :=
    numerator_law (m n) (s n) (hm n) (hs n) (P n) t u (tau n) ht.le (htau n) (e n) (he n) (hmean n)
      (hcov n) (β n)
  let cc := |L| * Real.sqrt (2*d)
  have hcc : 0 ≤ cc := by positivity
  have hband n : (P n).real {ω | |X n ω| ≤ cc} ≤ 2*cc/Real.sqrt (2*Real.pi*v n) := by
    rw [(hX n).measureReal_eq (p := fun z : ℝ ↦ |z| ≤ cc) (by measurability)]
    have h := GaussianSmallBalls.interval_density_bound 0 (Real.toNNReal (v n))
      (Real.toNNReal_pos.mpr (hv n)).ne' cc hcc
    rwa [Real.coe_toNNReal _ (hv n).le] at h
  have hvlim : Tendsto v atTop atTop := by
    have hm' : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hmlim
    have h := (hm'.atTop_mul_const htau0).atTop_add (tendsto_const_nhds (x := t))
    refine h.congr (fun n ↦ ?_)
    dsimp only [v]
    rw [htaupos n]
    ring
  have hbandlim : Tendsto (fun n ↦ 2*cc/Real.sqrt (2*Real.pi*v n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (Real.tendsto_sqrt_atTop).comp (hvlim.const_mul_atTop (by positivity))
  have hfar := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal)≠⊤)).comp (hfitt (d/2) (by positivity))
  simp only [ENNReal.toReal_zero,Function.comp_def] at hfar
  have hsum := hfar.add hbandlim
  rw [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ measureReal_nonneg)
  intro n
  dsimp only
  rw [law_cdf (m n) (s n) (β n) (e n) (P n) (he n).aemeasurable (fitt n) (hmfit n) L]
  have hsub : {ω | |contrast (rows (m n)) (s n) (fitt n ω) (design (m n) (s n) *ᵥ β n+e n ω)| ≤ L} ⊆
      {ω | d/2 < ‖fitt n ω-d‖} ∪ {ω | |X n ω| ≤ cc} := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt,not_le,Real.norm_eq_abs] at hh hω
    obtain ⟨h1,h2⟩ := hh
    rw [contrast_eq] at hω
    have hf := hft n ω
    have hsq : Real.sqrt (fitt n ω) ≤ Real.sqrt (2*d) := by
      apply Real.sqrt_le_sqrt
      have := (abs_le.mp h1).2
      linarith
    have hs0 := Real.sqrt_pos.mpr hf
    have hX' : |X n ω|=|X n ω/Real.sqrt (fitt n ω)| * Real.sqrt (fitt n ω) := by
      have h := div_mul_cancel₀ (X n ω) hs0.ne'
      calc |X n ω| = |X n ω/Real.sqrt (fitt n ω) * Real.sqrt (fitt n ω)| := by rw [h]
        _ = _ := by rw [abs_mul,abs_of_pos hs0]
    have hL : |X n ω/Real.sqrt (fitt n ω)| ≤ |L| := hω.trans (le_abs_self L)
    have : |X n ω| ≤ cc := by
      rw [hX']
      calc |X n ω/Real.sqrt (fitt n ω)| * Real.sqrt (fitt n ω) ≤ |L| * Real.sqrt (2*d) :=
            mul_le_mul hL hsq hs0.le (abs_nonneg L)
        _ = cc := rfl
    linarith
  calc (P n).real {ω | |contrast (rows (m n)) (s n) (fitt n ω) (design (m n) (s n) *ᵥ β n+e n ω)| ≤ L}
      ≤ (P n).real ({ω | d/2 < ‖fitt n ω-d‖} ∪ {ω | |X n ω| ≤ cc}) := measureReal_mono hsub (by finiteness)
    _ ≤ (P n).real {ω | d/2 < ‖fitt n ω-d‖}+(P n).real {ω | |X n ω| ≤ cc} := measureReal_union_le _ _
    _ ≤ ((P n) {ω | d/2 < ‖fitt n ω-d‖}).toReal+2*cc/Real.sqrt (2*Real.pi*v n) := by
        rw [Measure.real]; gcongr; exact hband n

/-- Consistency for fixed tau^2 > 0 and fixed B, at every nominal level
alpha ≥ 1/(B+1): the rejection probability tends to one. -/
theorem consistency_fixed {J : Type*} [Fintype J] [Nonempty J]
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n))
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω))
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j)
    (htaupos : ∀ n, tau n=tau 0) (htau0 : 0 < tau 0)
    (B : ℕ) (α : ℝ) (hαB : 1/((B : ℝ)+1) ≤ α) (hα1 : α < 1) :
    Tendsto (fun n ↦ ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (OObs (m n) (s n))))).real
        {z | fittedRank (rows (m n)) (s n) (fitt n z.1) (fun _ ↦ fitL n z.1) useCvM (useIndicator n z.1)
          (scale n z.1) (design (m n) (s n) *ᵥ β n+e n z.1) B z.2 ≤ ⌊α*(B+1 : ℕ)⌋₊}) atTop (𝓝 1) := by
  have hk1 : 1 ≤ ⌊α*(B+1 : ℕ)⌋₊ := by
    apply Nat.le_floor
    have hB : (0 : ℝ) < (B : ℝ)+1 := by positivity
    push_cast
    rw [div_le_iff₀ hB] at hαB
    linarith
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hαB
  have hkB : ⌊α*(B+1 : ℕ)⌋₊ ≤ B := by
    have hlt : α*(B+1 : ℕ) < (B+1 : ℕ) := by
      have hp : (0 : ℝ)<(B+1 : ℕ) := by positivity
      nlinarith
    have := (Nat.floor_lt (by positivity)).mpr hlt
    omega
  have hdiv := divergence P m s hm hs hmlim hslim t u ht hu tau htau K hK hupper e hme he hmean hcov β
    fitt fitL hmfit hft hfeasible restricted hfit htaupos htau0
  have hlim := ScalarFLimits.consistency_fixed
    (fun n ↦ (P n).map (fun ω ↦ |contrast (rows (m n)) (s n) (fitt n ω)
      (design (m n) (s n) *ᵥ β n+e n ω)|)) hdiv B ⌊α*(B+1 : ℕ)⌋₊ hk1
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [actual_scalar P m s hm hs t u ht tau htau e he hmean hcov β fitt fitL hmfit hft hfeasible
    useCvM useIndicator scale hscale n B _ hk1 hkB]

/-- Consistency for fixed tau^2 > 0 and any B → ∞, at every positive level. -/
theorem consistency_growing {J : Type*} [Fintype J] [Nonempty J]
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n))
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω))
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j)
    (htaupos : ∀ n, tau n=tau 0) (htau0 : 0 < tau 0)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ ((P n).prod (Measure.pi (fun _ : Fin (B n) ↦ standardNormalLaw (OObs (m n) (s n))))).real
        {z | fittedRank (rows (m n)) (s n) (fitt n z.1) (fun _ ↦ fitL n z.1) useCvM (useIndicator n z.1)
          (scale n z.1) (design (m n) (s n) *ᵥ β n+e n z.1) (B n) z.2 ≤ ⌊α*(B n+1 : ℕ)⌋₊}) atTop (𝓝 1) := by
  have hdiv := divergence P m s hm hs hmlim hslim t u ht hu tau htau K hK hupper e hme he hmean hcov β
    fitt fitL hmfit hft hfeasible restricted hfit htaupos htau0
  have hlim := ScalarFLimits.consistency_growing
    (fun n ↦ (P n).map (fun ω ↦ |contrast (rows (m n)) (s n) (fitt n ω)
      (design (m n) (s n) *ᵥ β n+e n ω)|)) hdiv B hB α hα
  apply hlim.congr'
  filter_upwards [RankRounding.eventually_interior B hB α hα hα1] with n hn
  rw [actual_scalar P m s hm hs t u ht tau htau e he hmean hcov β fitt fitL hmfit hft hfeasible
    useCvM useIndicator scale hscale n (B n) _ hn.1 hn.2]

/-- Local power (LP): for B → ∞ the rejection probability tends to
2[1-Phi(z_(1-alpha/2)/sqrt(1+c))]. -/
theorem local_power_growing {J : Type*} [Fintype J] [Nonempty J]
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (c : ℝ) (hc : 0 ≤ c) (hloc : Tendsto (fun n ↦ (m n : ℝ)*tau n/t) atTop (𝓝 c))
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n))
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω))
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (α q : ℝ) (hα : 0 < α) (hα1 : α < 1) (hq0 : 0 < q)
    (hq : cdf (gaussianReal 0 1) q=1-α/2) :
    Tendsto (fun n ↦ ((P n).prod (Measure.pi (fun _ : Fin (B n) ↦ standardNormalLaw (OObs (m n) (s n))))).real
        {z | fittedRank (rows (m n)) (s n) (fitt n z.1) (fun _ ↦ fitL n z.1) useCvM (useIndicator n z.1)
          (scale n z.1) (design (m n) (s n) *ᵥ β n+e n z.1) (B n) z.2 ≤ ⌊α*(B n+1 : ℕ)⌋₊}) atTop
      (𝓝 (2*(1-cdf (gaussianReal 0 1) (q/Real.sqrt (1+c))))) := by
  have hcdf := local_cdf P m s hm hs hmlim hslim t u ht hu tau htau K hK hupper c hc hloc e hme he hmean
    hcov β fitt fitL hmfit hft hfeasible restricted hfit
  have hv : Real.toNNReal (1+c)≠0 := (Real.toNNReal_pos.mpr (by linarith)).ne'
  have hlim := ScalarFLimits.ratio_growing
    (fun n ↦ (P n).map (fun ω ↦ |contrast (rows (m n)) (s n) (fitt n ω)
      (design (m n) (s n) *ᵥ β n+e n ω)|)) (Real.toNNReal (1+c)) hv hcdf B hB α q hα hα1 hq0 hq
  rw [Real.coe_toNNReal _ (by linarith)] at hlim
  apply hlim.congr'
  filter_upwards [RankRounding.eventually_interior B hB α hα hα1] with n hn
  rw [actual_scalar P m s hm hs t u ht tau htau e he hmean hcov β fitt fitL hmfit hft hfeasible
    useCvM useIndicator scale hscale n (B n) _ hn.1 hn.2]

/-- The fixed-B limiting power in the paper's displayed form. -/
theorem binomial_formula (B k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∫ x, MonteCarlo.binomCDF B k (refLaw.real {z | x ≤ z})
        ∂(gaussianReal 0 (Real.toNNReal (1+c))).map abs)=
      ∫ g, MonteCarlo.binomCDF B k (2*(1-cdf (gaussianReal 0 1) |Real.sqrt (1+c)*g|))
        ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 (Real.toNNReal (1+c))).map abs=
      (gaussianReal 0 1).map (fun g ↦ |Real.sqrt (1+c)*g|) := by
    have hl := limit_law (Real.sqrt (1+c))
    rw [Real.sq_sqrt (by linarith)] at hl
    rw [← hl,Measure.map_map measurable_abs (measurable_const_mul _)]
    rfl
  have htail : Antitone (fun x : ℝ ↦ refLaw.real {z | x ≤ z}) := by
    intro a b hab
    exact measureReal_mono (fun z hz ↦ hab.trans hz) (by finiteness)
  have hf : Measurable (fun x : ℝ ↦ MonteCarlo.binomCDF B k (refLaw.real {z | x ≤ z})) :=
    (MonteCarlo.binomCDF_continuous B k).measurable.comp htail.measurable
  rw [hmap,integral_map (by fun_prop) hf.aestronglyMeasurable]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro g
  dsimp only
  have h := GaussianAbsoluteTail.closed_tail 1 one_ne_zero |Real.sqrt (1+c)*g| (abs_nonneg _)
  rw [show {z : ℝ | |Real.sqrt (1+c)*g| ≤ z}=Set.Ici |Real.sqrt (1+c)*g| from rfl,h]

/-- Fixed B: the limiting power is 0 if floor(alpha(B+1)) = 0, and otherwise
E[Pr(Bin(B, 2[1-Phi(|sqrt(1+c) G|)]) ≤ K-1 | G)]. -/
theorem local_power_fixed {J : Type*} [Fintype J] [Nonempty J]
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (c : ℝ) (hc : 0 ≤ c) (hloc : Tendsto (fun n ↦ (m n : ℝ)*tau n/t) atTop (𝓝 c))
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ) (hmfit : ∀ n, Measurable (fitt n))
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω))
    (useCvM : Bool) (useIndicator : ℕ → Ω → J → Bool) (scale : ℕ → Ω → J → ℝ)
    (hscale : ∀ n, ∀ᵐ ω ∂P n, ∀ j, 0 < scale n ω j)
    (B : ℕ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (OObs (m n) (s n))))).real
        {z | fittedRank (rows (m n)) (s n) (fitt n z.1) (fun _ ↦ fitL n z.1) useCvM (useIndicator n z.1)
          (scale n z.1) (design (m n) (s n) *ᵥ β n+e n z.1) B z.2 ≤ ⌊α*(B+1 : ℕ)⌋₊}) atTop
      (𝓝 (if ⌊α*(B+1 : ℕ)⌋₊=0 then 0 else
        ∫ g, MonteCarlo.binomCDF B ⌊α*(B+1 : ℕ)⌋₊
          (2*(1-cdf (gaussianReal 0 1) |Real.sqrt (1+c)*g|)) ∂gaussianReal 0 1)) := by
  by_cases hk : ⌊α*(B+1 : ℕ)⌋₊=0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk),hk]
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    exact (ScalarFRankLaw.zero_cutoff (P n) (rows (m n)) (s n)
      (fun ω ↦ design (m n) (s n) *ᵥ β n+e n ω) (fitt n) (fun ω _ ↦ fitL n ω) useCvM
      (useIndicator n) (scale n) B).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    have hkB : ⌊α*(B+1 : ℕ)⌋₊ ≤ B := by
      have hlt : α*(B+1 : ℕ) < (B+1 : ℕ) := by
        have hp : (0 : ℝ)<(B+1 : ℕ) := by positivity
        nlinarith
      have := (Nat.floor_lt (by positivity)).mpr hlt
      omega
    have hcdf := local_cdf P m s hm hs hmlim hslim t u ht hu tau htau K hK hupper c hc hloc e hme he hmean
      hcov β fitt fitL hmfit hft hfeasible restricted hfit
    have hlim := ScalarFLimits.ratio_fixed
      (fun n ↦ (P n).map (fun ω ↦ |contrast (rows (m n)) (s n) (fitt n ω)
        (design (m n) (s n) *ᵥ β n+e n ω)|)) _ hcdf B _ (Nat.pos_of_ne_zero hk) hkB
    rw [binomial_formula B _ c hc] at hlim
    apply hlim.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [actual_scalar P m s hm hs t u ht tau htau e he hmean hcov β fitt fitL hmfit hft hfeasible
      useCvM useIndicator scale hscale n B _ (Nat.pos_of_ne_zero hk) hkB]

end ScalarFOCPower
end ResidualProcesses

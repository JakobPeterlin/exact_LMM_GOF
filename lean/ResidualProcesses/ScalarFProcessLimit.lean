import ResidualProcesses.ScalarFProcess
import ResidualProcesses.ScalarVarianceReplacement

/-! Generic supremum-norm limits for scalar-representation processes
z Δ_θ/√18. A primary path built from c_n X_n, with X_n exactly standard
normal, c_n → 1 and fitted parameters θ_n → θ in probability, converges in
distribution in `BoundedPath ℝ`; the conditional law of the secondary path
built from a fresh standard normal converges in probability to the same law.
No independence between X_n, c_n and θ_n is used. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFProcessLimit
open StochasticBounds LikelihoodPrediction BoundedProcesses ScalarFProcess
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite measure on the line has small tails. -/
theorem tail_choice (μ : Measure ℝ) [IsProbabilityMeasure μ] (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ μ.real {z | R < |z|} ≤ η := by
  have ht := StochasticBounds.norm_tail_vanishes μ
  have ht' := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp ht
  obtain ⟨n,hn⟩ := (ht'.eventually (ge_mem_nhds (show (0 : ℝ)<η from hη))).exists
  refine ⟨(n : ℝ)+1,by positivity,?_⟩
  simp only [Function.comp_apply] at hn
  refine le_trans (measureReal_mono ?_ (by finiteness)) hn
  intro x hx
  change (n : ℝ)<‖x‖
  change (n : ℝ)+1 < |x| at hx
  rw [Real.norm_eq_abs]
  linarith

/-- Continuity on a neighbourhood transfers convergence in probability of
the multiplier and parameters, for a stochastically bounded primary. -/
theorem small_difference (P : ℕ → Measure Ω)
    (g : ℝ × (ℝ × ℝ × ℝ) → ℝ) (θ : ℝ × ℝ × ℝ) (r : ℝ) (hr : 0 < r)
    (hgc : ContinuousOn g (Set.univ ×ˢ Metric.ball θ r))
    (X c : ℕ → Ω → ℝ) (θn : ℕ → Ω → ℝ × ℝ × ℝ)
    (hXb : Bounded P X) (hc : Converges P c 1) (hθ : Small P (fun n ω ↦ θn n ω-θ)) :
    Small P (fun n ω ↦ g (c n ω*X n ω,θn n ω)-g (X n ω,θ)) := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  obtain ⟨d,hd0,hd1,hd2⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have hdpos : 0 < d := ENNReal.ofReal_pos.mp hd1
  let η := d/3
  have hη : 0 < η := by positivity
  obtain ⟨R,hR,hRb⟩ := hXb η hη
  let K : Set (ℝ × (ℝ × ℝ × ℝ)) := Metric.closedBall (0 : ℝ) (2*R) ×ˢ Metric.closedBall θ (r/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKsub : K ⊆ Set.univ ×ˢ Metric.ball θ r := by
    intro p hp
    exact ⟨Set.mem_univ _,Metric.closedBall_subset_ball (by linarith) hp.2⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hgc.mono hKsub)) ε hε
  let η₁ := min 1 (δ/(2*(R+1)))
  let η₂ := min (r/2) (δ/2)
  have hη₁ : 0 < η₁ := lt_min one_pos (by positivity)
  have hη₂ : 0 < η₂ := lt_min (by positivity) (by positivity)
  have hcB := (hc (η₁/2) (by positivity)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  have hθB := (hθ (η₂/2) (by positivity)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  filter_upwards [hRb,hcB,hθB] with n hn1 hn2 hn3
  have hsub : {ω | ε < ‖g (c n ω*X n ω,θn n ω)-g (X n ω,θ)‖} ⊆
      ({ω | R < ‖X n ω‖} ∪ {ω | η₁/2 < ‖c n ω-1‖}) ∪ {ω | η₂/2 < ‖θn n ω-θ‖} := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at hh
    obtain ⟨⟨hX,hcc⟩,hth⟩ := hh
    rw [Real.norm_eq_abs] at hX hcc
    have hc1 : |c n ω-1| < η₁ := by linarith
    have hc2 : |c n ω| ≤ 2 := by
      have := abs_lt.mp (hc1.trans_le (min_le_left _ _))
      rw [abs_le]; constructor <;> linarith [this.1,this.2]
    have hth' : dist (θn n ω) θ < η₂ := by
      rw [dist_eq_norm]; linarith
    have hmem1 : (c n ω*X n ω,θn n ω) ∈ K := by
      refine ⟨?_,?_⟩
      · rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_mul]
        have := mul_le_mul hc2 hX (abs_nonneg _) (by norm_num)
        linarith
      · rw [Metric.mem_closedBall]
        exact (hth'.trans_le (min_le_left _ _)).le
    have hmem2 : (X n ω,θ) ∈ K := by
      refine ⟨?_,Metric.mem_closedBall_self (by linarith)⟩
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      linarith
    have hdist : dist (c n ω*X n ω,θn n ω) (X n ω,θ) < δ := by
      rw [Prod.dist_eq]
      apply max_lt
      · rw [Real.dist_eq]
        have he : c n ω*X n ω-X n ω=(c n ω-1)*X n ω := by ring
        rw [he,abs_mul]
        have h1 : |c n ω-1| * |X n ω| ≤ η₁*R :=
          mul_le_mul hc1.le hX (abs_nonneg _) hη₁.le
        have h2 : η₁*R ≤ δ/(2*(R+1))*R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
        have h3 : δ/(2*(R+1))*R < δ := by
          rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      · exact hth'.trans_le ((min_le_right _ _).trans (by linarith))
    have hg := hu _ hmem1 _ hmem2 hdist
    rw [Real.dist_eq] at hg
    change ε < ‖g (c n ω*X n ω,θn n ω)-g (X n ω,θ)‖ at hω
    rw [Real.norm_eq_abs] at hω
    linarith
  calc
    _ ≤ P n ({ω | R < ‖X n ω‖} ∪ {ω | η₁/2 < ‖c n ω-1‖})+P n {ω | η₂/2 < ‖θn n ω-θ‖} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (P n {ω | R < ‖X n ω‖}+P n {ω | η₁/2 < ‖c n ω-1‖})+P n {ω | η₂/2 < ‖θn n ω-θ‖} :=
      add_le_add_left (measure_union_le _ _) _
    _ ≤ (ENNReal.ofReal η+ENNReal.ofReal η)+ENNReal.ofReal η :=
      add_le_add (add_le_add hn1.le hn2.le) hn3.le
    _ = ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_add hη.le hη.le,← ENNReal.ofReal_add (by positivity) hη.le]
      congr 1
      dsimp [η]
      ring
    _ ≤ e := hd2.le

/-- Bounded measurable variables vanishing in probability have vanishing
means, for arbitrary triangular laws. -/
theorem integral_tendsto_of_small (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (h : ℕ → Ω → ℝ) (hm : ∀ n, AEStronglyMeasurable (h n) (P n)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n ω, |h n ω| ≤ C) (hs : Small P h) :
    Tendsto (fun n ↦ ∫ ω, h n ω ∂P n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := ε/(4*(C+1))
  have ha : 0 < a := by positivity
  have hsm := (hs (ε/2) (by positivity)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ha))
  filter_upwards [hsm] with n hn
  rw [Real.dist_eq,sub_zero]
  let h' := (hm n).mk (h n)
  have hh' : h n =ᵐ[P n] h' := (hm n).ae_eq_mk
  have hsm' : StronglyMeasurable h' := (hm n).stronglyMeasurable_mk
  let S := {ω | ε/2 < |h' ω|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hsm'.measurable.abs
  have hSm : (P n).real S ≤ a := by
    have heq : S=ᵐ[P n] {ω | ε/2 < ‖h n ω‖} := by
      filter_upwards [hh'] with ω hω
      change (ε/2 < |h' ω|)=(ε/2 < ‖h n ω‖)
      rw [Real.norm_eq_abs,hω]
    rw [Measure.real,measure_congr heq]
    exact ENNReal.toReal_le_of_le_ofReal ha.le hn.le
  have hI : Integrable (S.indicator (1 : Ω → ℝ)) (P n) := (integrable_const (1 : ℝ)).indicator hS
  have hb' : ∀ᵐ ω ∂P n, |h' ω| ≤ ε/2+C*S.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [hh'] with ω hω
    rw [← hω]
    by_cases hω' : ω ∈ S
    · rw [Set.indicator_of_mem hω',Pi.one_apply,mul_one]
      linarith [hb n ω,hε]
    · rw [Set.indicator_of_notMem hω',mul_zero,add_zero,hω]
      exact le_of_not_gt hω'
  have hint : Integrable (fun ω ↦ ε/2+C*S.indicator (1 : Ω → ℝ) ω) (P n) :=
    (integrable_const _).add (hI.const_mul C)
  have habsint : Integrable (fun ω ↦ |h' ω|) (P n) := by
    apply (integrable_const (ε/2+C)).mono' hsm'.aestronglyMeasurable.norm
    filter_upwards [hh'] with ω hω
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_abs,← hω]
    linarith [hb n ω]
  have habs : |∫ ω, h n ω ∂P n| ≤ ∫ ω, (ε/2+C*S.indicator (1 : Ω → ℝ) ω) ∂P n := by
    rw [integral_congr_ae hh']
    exact (abs_integral_le_integral_abs).trans (integral_mono_ae habsint hint hb')
  have hval : ∫ ω, (ε/2+C*S.indicator (1 : Ω → ℝ) ω) ∂P n=ε/2+C*(P n).real S := by
    rw [integral_add (integrable_const _) (hI.const_mul C),integral_const,integral_const_mul,
      integral_indicator_one hS]
    simp
  rw [hval] at habs
  have hCa : C*(P n).real S ≤ C*a := mul_le_mul_of_nonneg_left hSm hC
  have hCa' : C*a < ε/2 := by
    dsimp [a]
    rw [mul_div_assoc']
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  linarith

/-- The positive-scale region contains a ball about every positive-scale
parameter. -/
theorem ball_subset (θ : ℝ × ℝ × ℝ) (_hθ : 0 < θ.2.2) :
    (Set.univ : Set ℝ) ×ˢ Metric.ball θ θ.2.2 ⊆
      (Set.univ : Set ℝ) ×ˢ {θ' : ℝ × ℝ × ℝ | 0 < θ'.2.2} := by
  intro p hp
  refine ⟨Set.mem_univ _,?_⟩
  have h := hp.2
  rw [Metric.mem_ball] at h
  have h1 : dist p.2.2.2 θ.2.2 ≤ dist p.2 θ := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  rw [Real.dist_eq] at h1
  have := abs_lt.mp (lt_of_le_of_lt h1 h)
  change 0 < p.2.2.2
  linarith [this.1]

/-- Primary limit: the path built from c_n X_n and θ_n converges in
distribution in the supremum norm to the Gaussian path z Δ_θ/√18,
z ~ N(0,1). -/
theorem primary_limit [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (θ : ℝ × ℝ × ℝ) (hθ : 0 < θ.2.2)
    (X c : ℕ → Ω → ℝ) (θn : ℕ → Ω → ℝ × ℝ × ℝ)
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) (P n))
    (hmc : ∀ n, AEMeasurable (c n) (P n)) (hmθ : ∀ n, AEMeasurable (θn n) (P n))
    (hc : Converges P c 1) (hθn : Small P (fun n ω ↦ θn n ω-θ)) :
    TendstoInDistribution (fun n ω ↦ pathMap (c n ω*X n ω,θn n ω)) atTop
      (fun z ↦ pathMap (z,θ)) P (gaussianReal 0 1) := by
  have hmW n : AEMeasurable (fun ω ↦ pathMap (c n ω*X n ω,θn n ω)) (P n) :=
    pathMap_measurable.comp_aemeasurable (((hmc n).mul (hX n).aemeasurable).prodMk (hmθ n))
  have hmZ : AEMeasurable (fun z : ℝ ↦ pathMap (z,θ)) (gaussianReal 0 1) :=
    (pathMap_measurable.comp (measurable_id.prodMk measurable_const)).aemeasurable
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmW hmZ).mpr
  intro f
  let g : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun p ↦ f (pathMap p)
  have hgm : Measurable g := f.continuous.measurable.comp pathMap_measurable
  have hgb p : |g p| ≤ ‖f‖ := by
    have := f.norm_coe_le_norm (pathMap p)
    rwa [Real.norm_eq_abs] at this
  have hgc : ContinuousOn g (Set.univ ×ˢ Metric.ball θ θ.2.2) :=
    f.continuous.comp_continuousOn (pathMap_continuousOn.mono (ball_subset θ hθ))
  have hsd := small_difference P g θ θ.2.2 hθ hgc X c θn
    (ScalarVarianceReplacement.same_law_bounded P X _ hX) hc hθn
  have hint := integral_tendsto_of_small P (fun n ω ↦ g (c n ω*X n ω,θn n ω)-g (X n ω,θ))
    (fun n ↦ ((hgm.comp_aemeasurable (((hmc n).mul (hX n).aemeasurable).prodMk (hmθ n))).sub
      (hgm.comp_aemeasurable ((hX n).aemeasurable.prodMk aemeasurable_const))).aestronglyMeasurable)
    (2*‖f‖) (by positivity)
    (fun n ω ↦ (abs_sub _ _).trans (by linarith [hgb (c n ω*X n ω,θn n ω),hgb (X n ω,θ)])) hsd
  have hlaw n : (∫ ω, g (X n ω,θ) ∂P n)=∫ z, g (z,θ) ∂gaussianReal 0 1 := by
    have h := (hX n).integral_comp (f := fun z ↦ g (z,θ))
      (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    simpa only [Function.comp_def] using h
  have hbi n : Integrable (fun ω ↦ g (c n ω*X n ω,θn n ω)) (P n) :=
    (integrable_const ‖f‖).mono' (hgm.comp_aemeasurable
      (((hmc n).mul (hX n).aemeasurable).prodMk (hmθ n))).aestronglyMeasurable
      (Eventually.of_forall (fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb _))
  have hbi' n : Integrable (fun ω ↦ g (X n ω,θ)) (P n) :=
    (integrable_const ‖f‖).mono' (hgm.comp_aemeasurable
      ((hX n).aemeasurable.prodMk aemeasurable_const)).aestronglyMeasurable
      (Eventually.of_forall (fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb _))
  have hh := hint.add_const (∫ z, g (z,θ) ∂gaussianReal 0 1)
  rw [zero_add] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [integral_sub (hbi n) (hbi' n),hlaw n]
  simp only [g]
  ring

/-- Conditional secondary limit: for each data point the secondary path is
z Δ_{θ_n}/√18 with a fresh z ~ N(0,1); its expectation of every bounded
continuous functional converges in probability to the primary limit's. -/
theorem conditional_limit [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (P : ℕ → Measure Ω)
    (θ : ℝ × ℝ × ℝ) (hθ : 0 < θ.2.2) (θn : ℕ → Ω → ℝ × ℝ × ℝ)
    (hθn : Small P (fun n ω ↦ θn n ω-θ)) (f : BoundedContinuousFunction (BoundedPath ℝ) ℝ) :
    Converges P (fun n ω ↦ ∫ z, f (pathMap (z,θn n ω)) ∂gaussianReal 0 1)
      (∫ z, f (pathMap (z,θ)) ∂gaussianReal 0 1) := by
  let g : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun p ↦ f (pathMap p)
  have hgm : Measurable g := f.continuous.measurable.comp pathMap_measurable
  have hgb p : |g p| ≤ ‖f‖ := by
    have := f.norm_coe_le_norm (pathMap p)
    rwa [Real.norm_eq_abs] at this
  have hgc : ContinuousOn g (Set.univ ×ˢ Metric.ball θ θ.2.2) :=
    f.continuous.comp_continuousOn (pathMap_continuousOn.mono (ball_subset θ hθ))
  let r := θ.2.2
  intro ε hε
  let a := ε/(4*(‖f‖+1))
  have ha : 0 < a := by positivity
  obtain ⟨R,hR,hRt⟩ := tail_choice (gaussianReal 0 1) a ha
  let K : Set (ℝ × (ℝ × ℝ × ℝ)) := Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall θ (r/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKsub : K ⊆ Set.univ ×ˢ Metric.ball θ r := by
    intro p hp
    exact ⟨Set.mem_univ _,Metric.closedBall_subset_ball (by dsimp [r]; linarith) hp.2⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hgc.mono hKsub)) (ε/2) (by positivity)
  let η := min (r/2) δ
  have hη : 0 < η := lt_min (by dsimp [r]; linarith) hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hθn (η/2) (by positivity))
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  by_contra hh
  change ¬(η/2 < ‖θn n ω-θ‖) at hh
  have hd : dist (θn n ω) θ < η := by rw [dist_eq_norm]; linarith [le_of_not_gt hh]
  -- pointwise closeness on the bulk of the Gaussian law
  let S := {z : ℝ | R < |z|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_abs
  have hpt z : |g (z,θn n ω)-g (z,θ)| ≤ ε/2+2*‖f‖*S.indicator (1 : ℝ → ℝ) z := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz,Pi.one_apply,mul_one]
      have := (abs_sub _ _).trans (add_le_add (hgb (z,θn n ω)) (hgb (z,θ)))
      linarith
    · rw [Set.indicator_of_notMem hz,mul_zero,add_zero]
      have hz' : |z| ≤ R := le_of_not_gt hz
      have hm1 : (z,θn n ω) ∈ K := by
        refine ⟨by rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs],?_⟩
        rw [Metric.mem_closedBall]
        exact (hd.trans_le (min_le_left _ _)).le
      have hm2 : (z,θ) ∈ K := ⟨by rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs],
        Metric.mem_closedBall_self (by dsimp [r]; linarith)⟩
      have hdist : dist (z,θn n ω) (z,θ) < δ := by
        rw [Prod.dist_eq,dist_self]
        exact max_lt hδ (hd.trans_le (min_le_right _ _))
      have := hu _ hm1 _ hm2 hdist
      rw [Real.dist_eq] at this
      exact this.le
  have hI : Integrable (S.indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hi1 : Integrable (fun z ↦ g (z,θn n ω)) (gaussianReal 0 1) :=
    (integrable_const ‖f‖).mono' (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (fun z ↦ by rw [Real.norm_eq_abs]; exact hgb _))
  have hi2 : Integrable (fun z ↦ g (z,θ)) (gaussianReal 0 1) :=
    (integrable_const ‖f‖).mono' (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (fun z ↦ by rw [Real.norm_eq_abs]; exact hgb _))
  have hbound : |∫ z, g (z,θn n ω) ∂gaussianReal 0 1-∫ z, g (z,θ) ∂gaussianReal 0 1| ≤
      ε/2+2*‖f‖*(gaussianReal 0 1).real S := by
    rw [← integral_sub hi1 hi2]
    refine (abs_integral_le_integral_abs).trans ?_
    have hmono : ∫ z, |g (z,θn n ω)-g (z,θ)| ∂gaussianReal 0 1 ≤
        ∫ z, (ε/2+2*‖f‖*S.indicator (1 : ℝ → ℝ) z) ∂gaussianReal 0 1 :=
      integral_mono (hi1.sub hi2).abs ((integrable_const (ε/2)).add (hI.const_mul (2*‖f‖)))
        (fun z ↦ hpt z)
    have hval : ∫ z, (ε/2+2*‖f‖*S.indicator (1 : ℝ → ℝ) z) ∂gaussianReal 0 1=
        ε/2+2*‖f‖*(gaussianReal 0 1).real S := by
      rw [integral_add (integrable_const _) (hI.const_mul _),integral_const,integral_const_mul,
        integral_indicator_one hS]
      simp
    calc _ = ∫ z, |g (z,θn n ω)-g (z,θ)| ∂gaussianReal 0 1 := rfl
      _ ≤ _ := hmono
      _ = _ := hval
  have hsmall : 2*‖f‖*(gaussianReal 0 1).real S < ε/2 := by
    have h1 : 2*‖f‖*(gaussianReal 0 1).real S ≤ 2*‖f‖*a :=
      mul_le_mul_of_nonneg_left hRt (by positivity)
    have h2 : 2*‖f‖*a < ε/2 := by
      dsimp [a]
      rw [mul_div_assoc']
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith [norm_nonneg f]
    linarith
  change ε < ‖∫ z, g (z,θn n ω) ∂gaussianReal 0 1-∫ z, g (z,θ) ∂gaussianReal 0 1‖ at hω
  rw [Real.norm_eq_abs] at hω
  linarith

/-- Continuous mapping at a constant for metric-space valued maps, in outer
probability and without measurability. -/
theorem small_dist_of_continuousAt {E F : Type*} [NormedAddCommGroup E] [PseudoMetricSpace F]
    (P : ℕ → Measure Ω) (Φ : E → F) (θ : E) (hΦ : ContinuousAt Φ θ)
    (θn : ℕ → Ω → E) (hθn : Small P (fun n ω ↦ θn n ω-θ)) :
    Small P (fun n ω ↦ dist (Φ (θn n ω)) (Φ θ)) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hΦ ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hθn (δ/2) (by positivity))
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  change δ/2 < ‖θn n ω-θ‖
  by_contra hh
  have hclose : dist (θn n ω) θ < δ := by
    rw [dist_eq_norm]
    linarith [le_of_not_gt hh]
  have h := hd hclose
  change ε < ‖dist (Φ (θn n ω)) (Φ θ)‖ at hω
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg] at hω
  linarith

end ScalarFProcessLimit
end ResidualProcesses

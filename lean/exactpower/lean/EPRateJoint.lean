import EPRateML

/-! **Theorem `thm:consistency-main` and Corollary `cor:exact-consistency` in
the printed unconditional form.**

The conditional statements of modules `EPActual` and `EPRateML` say that the
conditional probability, given the data `ω`, of `{p̂ > 1/(B+1)}` tends to
zero in probability.  The printed statements are about the joint law of the
data and the Monte Carlo draws: `Pr(p̂ ≤ α) → 1` for every fixed `B` with
`α(B+1) ≥ 1` (`J ≤ α(B+1)` for the minimum-`p` rule), and
`Pr{p̂ > 1/(B+1)} ≤ B C_T/(r δ²) + o(1)`.  The joint law is the product
`P ⊗ N(0, I)^{⊗B}` of the law `P` of the data and the law of the `B`
independent standard Gaussian vectors; the rejection event is assumed to be
measurable in the product (hypothesis `hE`, a measurability input: the joint
probability of a non-measurable set is not defined by the product measure).

* `lintegral_tendsto_zero`: a `[0,1]`-valued function that tends to zero in
  probability has integral tending to zero;
* `joint_tendsto_one`: from the conditional statement to `Pr(p̂ ≤ α) → 1`;
* `joint_le_of_cond`, `joint_bound_seq`: from the conditional bound on
  `{τ ≥ δ}` to the unconditional bound `K + P(τ < δ)` (the content of
  `unconditional_bound`, without its measurability hypothesis on `τ`);
* `ks_joint`, `grid_joint`, `rms_joint`, `minp_joint`: Theorem
  `thm:consistency-main`, unconditional form;
* `*_consistency_joint`, `*_offset_joint`: Corollary `cor:exact-consistency`
  (a)–(c), `Pr(p̂ ≤ α) → 1`;
* `*_consistency_joint_bound`, `*_offset_joint_bound`: the last sentence of
  the corollary, `Pr{p̂ > 1/(B+1)} ≤ B C_T/(r δ²) + o(1)` with `δ = c_m/2` in
  (a), any `0 < δ < √c_m` in (b) and the `δ` of the hypothesis in (c).

All fits are ML or REML (`RateML.profiledSigma`). -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace EP
namespace RateJoint

open ResidualProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels BoundedProcesses
open RateML

section Generic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A `[0,1]`-valued function that tends to zero in probability has
integral tending to zero (no measurability needed). -/
theorem lintegral_tendsto_zero (P : Measure Ω) [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ≥0∞)
    (hf1 : ∀ m ω, f m ω ≤ 1)
    (hf : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < f m ω}) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫⁻ ω, f m ω ∂P) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  by_cases htop : e = ⊤
  · exact Eventually.of_forall (fun m ↦ htop ▸ le_top)
  have hepos : 0 < e.toReal := ENNReal.toReal_pos he.ne' htop
  set ε := e.toReal / 2 with hεdef
  have hεpos : 0 < ε := by positivity
  have hsum : ENNReal.ofReal ε + ENNReal.ofReal ε = e := by
    rw [← ENNReal.ofReal_add hεpos.le hεpos.le, hεdef, add_halves, ENNReal.ofReal_toReal htop]
  have hev := (ENNReal.tendsto_nhds_zero.mp (hf ε hεpos)) (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hεpos)
  filter_upwards [hev] with m hm
  calc ∫⁻ ω, f m ω ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal ε +
          {ω | ENNReal.ofReal ε < f m ω}.indicator (fun _ ↦ (1:ℝ≥0∞)) ω) ∂P := by
        refine lintegral_mono (fun ω ↦ ?_)
        by_cases h : ENNReal.ofReal ε < f m ω
        · rw [Set.indicator_of_mem (show ω ∈ {ω | ENNReal.ofReal ε < f m ω} from h)]
          exact (hf1 m ω).trans le_add_self
        · exact (not_lt.mp h).trans le_self_add
    _ = ∫⁻ _ω, ENNReal.ofReal ε ∂P +
          ∫⁻ ω, {ω | ENNReal.ofReal ε < f m ω}.indicator (fun _ ↦ (1:ℝ≥0∞)) ω ∂P :=
        lintegral_add_left measurable_const _
    _ ≤ ENNReal.ofReal ε + 1 * P {ω | ENNReal.ofReal ε < f m ω} := by
        rw [lintegral_const, measure_univ, mul_one]
        exact add_le_add le_rfl (lintegral_indicator_const_le _ _)
    _ ≤ e := by
        rw [one_mul, ← hsum]
        exact add_le_add le_rfl hm

/-- **From the conditional statement to `Pr(p̂ ≤ α) → 1`.**  If the
conditional probability of `{θ < p̂}` given the data tends to zero in
probability, `θ ≤ α`, and the event is measurable in the product, then the
joint probability of `{p̂ ≤ α}` under `P ⊗ L` tends to one. -/
theorem joint_tendsto_one (P : Measure Ω) [IsProbabilityMeasure P] {Ξ : ℕ → Type*}
    [∀ m, MeasurableSpace (Ξ m)] (L : ∀ m, Measure (Ξ m)) [∀ m, IsProbabilityMeasure (L m)]
    (pv : ∀ m, Ω × Ξ m → ℝ) (θ α : ℝ) (hθα : θ ≤ α)
    (hE : ∀ m, MeasurableSet {q : Ω × Ξ m | θ < pv m q})
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      L m {ξ | θ < pv m (ω, ξ)}}) atTop (𝓝 0)) :
    Tendsto (fun m ↦ (P.prod (L m)) {q | pv m q ≤ α}) atTop (𝓝 1) := by
  have hrej : Tendsto (fun m ↦ (P.prod (L m)) {q : Ω × Ξ m | θ < pv m q}) atTop (𝓝 0) := by
    have h := lintegral_tendsto_zero P (fun m ω ↦ L m {ξ | θ < pv m (ω, ξ)})
      (fun m ω ↦ prob_le_one) hcond
    refine h.congr (fun m ↦ ?_)
    rw [Measure.prod_apply (hE m)]
    rfl
  have hlow : Tendsto (fun m ↦ 1 - (P.prod (L m)) {q : Ω × Ξ m | θ < pv m q}) atTop (𝓝 1) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds hrej (Or.inl ENNReal.one_ne_top)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m ↦ ?_)
    (fun m ↦ prob_le_one)
  rw [← prob_compl_eq_one_sub (hE m)]
  apply measure_mono
  intro q hq
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hq ⊢
  exact hq.trans hθα

/-- **The unconditional bound for one sample**: if the conditional
probability of `{θ < p̂}` is at most `K` whenever `τ ≥ δ`, the joint
probability is at most `K + P(τ < δ)`. -/
theorem joint_le_of_cond (P : Measure Ω) [IsProbabilityMeasure P] {Ξ : Type*}
    [MeasurableSpace Ξ] (L : Measure Ξ) [IsProbabilityMeasure L] (pv : Ω × Ξ → ℝ) (θ : ℝ)
    (hE : MeasurableSet {q : Ω × Ξ | θ < pv q}) (τ : Ω → ℝ) (δ : ℝ) (K : ℝ≥0∞)
    (hbound : ∀ ω, δ ≤ τ ω → L {ξ | θ < pv (ω, ξ)} ≤ K) :
    (P.prod L) {q | θ < pv q} ≤ K + P {ω | τ ω < δ} := by
  rw [Measure.prod_apply hE]
  calc ∫⁻ ω, L (Prod.mk ω ⁻¹' {q | θ < pv q}) ∂P
      ≤ ∫⁻ ω, (K + {ω | τ ω < δ}.indicator (fun _ ↦ (1:ℝ≥0∞)) ω) ∂P := by
        refine lintegral_mono (fun ω ↦ ?_)
        by_cases h : τ ω < δ
        · rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < δ} from h)]
          exact prob_le_one.trans le_add_self
        · exact (hbound ω (not_lt.mp h)).trans le_self_add
    _ = ∫⁻ _ω, K ∂P + ∫⁻ ω, {ω | τ ω < δ}.indicator (fun _ ↦ (1:ℝ≥0∞)) ω ∂P :=
        lintegral_add_left measurable_const _
    _ ≤ K + 1 * P {ω | τ ω < δ} := by
        rw [lintegral_const, measure_univ, mul_one]
        exact add_le_add le_rfl (lintegral_indicator_const_le _ _)
    _ = K + P {ω | τ ω < δ} := by rw [one_mul]

/-- **The unconditional bound along a sequence**: `Pr{θ < p̂} ≤ K_m + o(1)`
when the conditional bound `K_m` holds on `{τ ≥ δ}` and `P(τ < δ) → 0`. -/
theorem joint_bound_seq (P : Measure Ω) [IsProbabilityMeasure P] {Ξ : ℕ → Type*}
    [∀ m, MeasurableSpace (Ξ m)] (L : ∀ m, Measure (Ξ m)) [∀ m, IsProbabilityMeasure (L m)]
    (pv : ∀ m, Ω × Ξ m → ℝ) (θ : ℝ) (hE : ∀ m, MeasurableSet {q : Ω × Ξ m | θ < pv m q})
    (τ : ℕ → Ω → ℝ) (δ : ℝ) (K : ℕ → ℝ≥0∞)
    (hbound : ∀ m ω, δ ≤ τ m ω → L m {ξ | θ < pv m (ω, ξ)} ≤ K m)
    (hτ : Tendsto (fun m ↦ P {ω | τ m ω < δ}) atTop (𝓝 0)) :
    ∃ o : ℕ → ℝ≥0∞, Tendsto o atTop (𝓝 0) ∧
      ∀ m, (P.prod (L m)) {q | θ < pv m q} ≤ K m + o m :=
  ⟨fun m ↦ P {ω | τ m ω < δ}, hτ,
    fun m ↦ joint_le_of_cond P (L m) (pv m) θ (hE m) (τ m) δ (K m) (hbound m)⟩

/-- `α(B+1) ≥ 1` gives `1/(B+1) ≤ α`. -/
theorem one_div_le (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1)) : 1 / ((B:ℝ) + 1) ≤ α := by
  rw [div_le_iff₀ (by positivity)]
  exact hα

/-- `J ≤ α(B+1)` gives `J/(B+1) ≤ α`. -/
theorem card_div_le (B J : ℕ) (α : ℝ) (hα : (J:ℝ) ≤ α * ((B:ℝ) + 1)) :
    (J : ℝ) / ((B + 1 : ℕ) : ℝ) ≤ α := by
  rw [div_le_iff₀ (by positivity)]
  push_cast
  exact hα

/-- The rate bound is monotone in `τ ≥ δ`. -/
theorem rate_le_delta (K r d δ : ℝ) (hK : 0 ≤ K) (hr : 0 < r) (hδ : 0 < δ) (hd : δ ≤ d) :
    ENNReal.ofReal (K / (r * d ^ 2)) ≤ ENNReal.ofReal (K / (r * δ ^ 2)) :=
  ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hK (by positivity) (by gcongr))

/-- `δ ≤ Δ/s` with `s, δ > 0` gives `Δ > 0`. -/
theorem pos_of_le_div (Δ s δ : ℝ) (hs : 0 < s) (hδ : 0 < δ) (h : δ ≤ Δ / s) : 0 < Δ :=
  (div_pos_iff_of_pos_right hs).mp (lt_of_lt_of_le hδ h)

end Generic

/-! ### Theorem `thm:consistency-main`, unconditional form -/

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ p : ℕ → Type*} [∀ m, Fintype (ι m)] [∀ m, Nonempty (ι m)]
  [∀ m, DecidableEq (ι m)] [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)]
  [∀ m, Fintype (p m)] [∀ m, DecidableEq (p m)]

/-- **Theorem `thm:consistency-main`, unconditional form, whole-line KS
statistic, ML or REML fit**: if `r τ² → ∞` in probability, then
`Pr(p̂ ≤ α) → 1` under the joint law of the data and the draws, for every
fixed `B` with `α(B+1) ≥ 1` (`RateML.ks_rate_ml` with `joint_tendsto_one`). -/
theorem ks_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (ksSeminorm σw hσb (u m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        ksSeminorm σw hσb (u m ω) (c m ω)) 0 /
        Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ ks_rate_ml P Z X hr σw hσb hanti hleft u y c σ G hG β ν hν hνn hσdef B hρ ε hε)

/-- **Theorem `thm:consistency-main`, unconditional form, grid statistic
`K_n`, ML or REML fit** (`RateML.grid_rate_ml` with `joint_tendsto_one`). -/
theorem grid_joint (P : Measure Ω) [IsProbabilityMeasure P] {K : ℕ → Type}
    [∀ m, Fintype (K m)] [∀ m, Nonempty (K m)]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (t : ∀ m, Ω → K m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) 0 /
        Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k))
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k)) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k))
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k)) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ grid_rate_ml P Z X hr σw hσb hanti hleft u y c t σ G hG β ν hν hνn hσdef B hρ
      ε hε)

/-- **Theorem `thm:consistency-main`, unconditional form, root-mean-square
statistic, ML or REML fit** (`RateML.rms_rate_ml` with `joint_tendsto_one`). -/
theorem rms_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) 0 /
        Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) (c m q.1 + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) (c m q.1 + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ rms_rate_ml P Z X hr μ s hsm hs y c σ G hG β ν hν hνn hσdef B hρ ε hε)

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, unconditional
form, ML or REML fit**: if one column `j₀` (with second moment at most
`C d²`) has `r τ² → ∞` in probability and `J ≤ α(B+1)`, then
`Pr(p̂_min ≤ α) → 1` (`RateML.minp_rate_ml` with `joint_tendsto_one`). -/
theorem minp_joint (P : Measure Ω) [IsProbabilityMeasure P] {J : Type*} [Fintype J]
    [Nonempty J]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (T : ∀ m, Ω → J → Seminorm ℝ (ι m → ℝ)) (c : ∀ m, Ω → J → ι m → ℝ) (j₀ : J)
    (C : ℝ) (hC : 0 ≤ C)
    (hmeas : ∀ m ω a, Measurable (fun ξ ↦ T m ω j₀ (draw (Z m) (X m) a ξ)))
    (hmom : ∀ m ω a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (T m ω j₀ (draw (Z m) (X m) a ξ) ^ 2)
      ∂(standardNormalLaw (ι m)) ≤
        ENNReal.ofReal (C * (a ^ 2 / noiseDimension (Z m) (X m))))
    (y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : (Fintype.card J : ℝ) ≤ α * ((B:ℝ) + 1))
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (T m ω j₀ (c m ω j₀ + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        T m ω j₀ (c m ω j₀)) 0 / Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) |
      (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
        (fun j ↦ T m q.1 j (c m q.1 j + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)),
          fun b j ↦ T m q.1 j (c m q.1 j + draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b)))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | ScaleRankLaw.pvalue B
        (fun j ↦ T m q.1 j (c m q.1 j + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)),
          fun b j ↦ T m q.1 j (c m q.1 j + draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    ((Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ)) α (card_div_le B (Fintype.card J) α hα) hE
    (fun ε hε ↦ minp_rate_ml P Z X hr T c j₀ C hC hmeas hmom y σ G hG β ν hν hνn hσdef B hρ
      ε hε)

/-! ### Corollary `cor:exact-consistency` (a), unconditional form -/

/-- **Corollary `cor:exact-consistency` (a), whole-line KS statistic,
unconditional form, ML or REML fit**: under (P1)–(P3) and `r → ∞`,
`Pr(p̂ ≤ α) → 1` (`RateML.ks_consistency_ml` with `joint_tendsto_one`). -/
theorem ks_consistency_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (What Wstar : ℕ → Ω → BoundedPath ℝ) (mfun : ℕ → Ω → ℝ → ℝ) (tn : ℕ → Ω → ℝ)
    (hW : ∀ m ω t, What m ω t = pathVal (weightVec σw (u m ω) t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (cm : ℝ) (hc : 0 < cm)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < cm}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (Fintype.card (ι m))-mfun m ω (tn m ω)|})
      atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1) ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) x)
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1) ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) x)
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ ks_consistency_ml P Z X hr σw hσb hanti hleft u y σ G hG β ν hν hνn hσdef B
      What Wstar mfun tn hW cm hc hP1 hP2 hP3 hrt ε hε)

/-- **Corollary `cor:exact-consistency`, last sentence, case (a), whole-line
KS statistic, ML or REML fit**: under (P1)–(P3),
`Pr{p̂ > 1/(B+1)} ≤ B C_KS/(r (c_m/2)²) + o(1)` with `C_KS = 2`; the `o(1)`
term is `P(‖Ŵ‖/√n < c_m/2)` (`Consistency.primary_statistic_diverges`,
`RateML.power_whole_line_ml`, `joint_bound_seq`). -/
theorem ks_consistency_joint_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ)
    (What Wstar : ℕ → Ω → BoundedPath ℝ) (mfun : ℕ → Ω → ℝ → ℝ) (tn : ℕ → Ω → ℝ)
    (hW : ∀ m ω t, What m ω t = pathVal (weightVec σw (u m ω) t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (cm : ℝ) (hc : 0 < cm)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < cm}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (Fintype.card (ι m))-mfun m ω (tn m ω)|})
      atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1) ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) x)
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    ∃ o : ℕ → ℝ≥0∞, Tendsto o atTop (𝓝 0) ∧ ∀ m,
      (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
        {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
          (ksSeminorm σw hσb (u m q.1) ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
          (fun x ↦ ksSeminorm σw hσb (u m q.1) x)
          (fun b ↦ draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))} ≤
        ENNReal.ofReal (B * 2 / (noiseDimension (Z m) (X m) * (cm / 2) ^ 2)) + o m := by
  have hsq : ∀ m, 0 < Real.sqrt (Fintype.card (ι m) : ℝ) :=
    fun m ↦ Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  refine joint_bound_seq P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _ _ hE
    (fun m ω ↦ ‖What m ω‖ / Real.sqrt (Fintype.card (ι m))) (cm / 2) _
    (fun m ω hτ ↦ ?_) ?_
  · have hτ' : cm / 2 ≤ ‖What m ω‖ / Real.sqrt (Fintype.card (ι m)) := hτ
    rw [Actual.norm_eq_ks σw hσb (u m ω) _ (What m ω) (hW m ω)] at hτ'
    have hpos := pos_of_le_div _ _ _ (hsq m) (by positivity) hτ'
    have h := power_whole_line_ml (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (y m ω)
      (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) 0 B
      (by simpa only [zero_add, map_zero, sub_zero] using hpos)
    simp only [zero_add, map_zero, sub_zero] at h
    exact h.trans (rate_le_delta _ _ _ _ (by positivity) (by exact_mod_cast hr m)
      (by positivity) hτ')
  · refine (Consistency.primary_statistic_diverges P (fun m ↦ Fintype.card (ι m)) What Wstar
      mfun tn cm hc hP1 hP2 hP3).congr (fun m ↦ ?_)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_lt_iff₀ (hsq m)]

/-- **Corollary `cor:exact-consistency` (a), grid statistic `K_n` on the
fitted grid, unconditional form, ML or REML fit**: under (P1)–(P3), (P1-G)
(`hG1`) and `r → ∞`, `Pr(p̂ ≤ α) → 1` (`RateML.grid_consistency_ml` with
`joint_tendsto_one`). -/
theorem grid_consistency_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (What Wstar : ℕ → Ω → BoundedPath ℝ) (mfun : ℕ → Ω → ℝ → ℝ) (tn : ℕ → Ω → ℝ)
    (grid : (m : ℕ) → Ω → Fin (Fintype.card (ι m)) → ℝ)
    (index : (m : ℕ) → Ω → Fin (Fintype.card (ι m)))
    (hW : ∀ m ω t, What m ω t = pathVal (weightVec σw (u m ω) t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (cm : ℝ) (hc : 0 < cm)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < cm}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (Fintype.card (ι m))-mfun m ω (tn m ω)|})
      atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (hG1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/
        Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (grid m q.1 k))
          ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (grid m q.1 k)) x)
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (grid m q.1 k))
          ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (grid m q.1 k)) x)
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ grid_consistency_ml P Z X hr σw hσb hanti hleft u y σ G hG β ν hν hνn hσdef B
      What Wstar mfun tn grid index hW cm hc hP1 hP2 hP3 hG1 hrt ε hε)

/-- **Corollary `cor:exact-consistency`, last sentence, case (a), grid
statistic `K_n`, ML or REML fit**: under (P1)–(P3) and (P1-G),
`Pr{p̂ > 1/(B+1)} ≤ B C_KS/(r (c_m/2)²) + o(1)`, `C_KS = 2`
(`FittedGridConsistency.primary_grid_statistic_diverges`,
`RateML.power_grid_ml`, `joint_bound_seq`). -/
theorem grid_consistency_joint_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ)
    (What Wstar : ℕ → Ω → BoundedPath ℝ) (mfun : ℕ → Ω → ℝ → ℝ) (tn : ℕ → Ω → ℝ)
    (grid : (m : ℕ) → Ω → Fin (Fintype.card (ι m)) → ℝ)
    (index : (m : ℕ) → Ω → Fin (Fintype.card (ι m)))
    (hW : ∀ m ω t, What m ω t = pathVal (weightVec σw (u m ω) t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (cm : ℝ) (hc : 0 < cm)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < cm}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (Fintype.card (ι m))-mfun m ω (tn m ω)|})
      atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (hG1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/
        Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (grid m q.1 k))
          ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (grid m q.1 k)) x)
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    ∃ o : ℕ → ℝ≥0∞, Tendsto o atTop (𝓝 0) ∧ ∀ m,
      (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
        {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (grid m q.1 k))
          ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (grid m q.1 k)) x)
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))} ≤
        ENNReal.ofReal (B * 2 / (noiseDimension (Z m) (X m) * (cm / 2) ^ 2)) + o m := by
  have hsq : ∀ m, 0 < Real.sqrt (Fintype.card (ι m) : ℝ) :=
    fun m ↦ Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have : ∀ m, Nonempty (Fin (Fintype.card (ι m))) :=
    fun m ↦ Fin.pos_iff_nonempty.mp Fintype.card_pos
  refine joint_bound_seq P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _ _ hE
    (fun m ω ↦ ‖FittedGridConsistency.gridValues (What m ω) (grid m ω)‖ /
      Real.sqrt (Fintype.card (ι m))) (cm / 2) _ (fun m ω hτ ↦ ?_) ?_
  · have hτ' : cm / 2 ≤ ‖FittedGridConsistency.gridValues (What m ω) (grid m ω)‖ /
        Real.sqrt (Fintype.card (ι m)) := hτ
    rw [Actual.norm_grid_eq σw (u m ω) _ (What m ω) (hW m ω) (grid m ω)] at hτ'
    have hpos := pos_of_le_div _ _ _ (hsq m) (by positivity) hτ'
    have h := power_grid_ml (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (grid m ω) (y m ω)
      (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) 0 B
      (by simpa only [zero_add, map_zero, sub_zero] using hpos)
    simp only [zero_add, map_zero, sub_zero] at h
    exact h.trans (rate_le_delta _ _ _ _ (by positivity) (by exact_mod_cast hr m)
      (by positivity) hτ')
  · refine (FittedGridConsistency.primary_grid_statistic_diverges P (fun m ↦ Fintype.card (ι m))
      What Wstar mfun tn grid index cm hc hP1 hP2 hP3 hG1).congr (fun m ↦ ?_)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_lt_iff₀ (hsq m)]

/-- **Corollary `cor:exact-consistency` (b), root-CvM statistic,
unconditional form, ML or REML fit**: under (P3), the two root-CvM conditions
and `r → ∞`, `Pr(p̂ ≤ α) → 1` (`RateML.rms_consistency_ml` with
`joint_tendsto_one`). -/
theorem rms_consistency_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (What Wstar mfun : ℕ → Ω → BoundedPath ℝ)
    (hW : ∀ m ω t, What m ω t = pathVal (s m ω t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (hmm : ∀ m ω, AEStronglyMeasurable (fun t ↦ mfun m ω t) (μ m ω))
    (cm : ℝ)
    (hP1 : Tendsto (fun m ↦ P {ω | eLpNorm (fun t ↦ mfun m ω t) 2 (μ m ω) <
      ENNReal.ofReal (Real.sqrt cm)}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖(Real.sqrt (Fintype.card (ι m)))⁻¹ • Wstar m ω - mfun m ω‖}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω - Wstar m ω‖ / Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) (hδc : δ < Real.sqrt cm)
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) x)
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) x)
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ rms_consistency_ml P Z X hr μ s hsm hs y σ G hG β ν hν hνn hσdef B
      What Wstar mfun hW hmm cm hP1 hP2 hP3 δ hδ hδc hrt ε hε)

/-- **Corollary `cor:exact-consistency`, last sentence, case (b), root-CvM
statistic, ML or REML fit**: for any `0 < δ < √c_m`,
`Pr{p̂ > 1/(B+1)} ≤ B C_CvM/(r δ²) + o(1)`, `C_CvM = 1`
(`rootCvm_primary_diverges`, `RateML.power_bound_rms_ml`, `joint_bound_seq`). -/
theorem rms_consistency_joint_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ)
    (What Wstar mfun : ℕ → Ω → BoundedPath ℝ)
    (hW : ∀ m ω t, What m ω t = pathVal (s m ω t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (hmm : ∀ m ω, AEStronglyMeasurable (fun t ↦ mfun m ω t) (μ m ω))
    (cm : ℝ)
    (hP1 : Tendsto (fun m ↦ P {ω | eLpNorm (fun t ↦ mfun m ω t) 2 (μ m ω) <
      ENNReal.ofReal (Real.sqrt cm)}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖(Real.sqrt (Fintype.card (ι m)))⁻¹ • Wstar m ω - mfun m ω‖}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω - Wstar m ω‖ / Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) (hδc : δ < Real.sqrt cm)
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) x)
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b))}) :
    ∃ o : ℕ → ℝ≥0∞, Tendsto o atTop (𝓝 0) ∧ ∀ m,
      (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
        {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          ((σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) x)
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b))} ≤
        ENNReal.ofReal (B * 1 / (noiseDimension (Z m) (X m) * δ ^ 2)) + o m := by
  have hsq : ∀ m, 0 < Real.sqrt (Fintype.card (ι m) : ℝ) :=
    fun m ↦ Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hWm : ∀ m ω, AEStronglyMeasurable (fun t ↦ What m ω t) (μ m ω) := by
    intro m ω
    have hfun : (fun t ↦ What m ω t) = fun t ↦ (Real.sqrt (Fintype.card (ι m)))⁻¹ *
        (s m ω t ⬝ᵥ ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω))) := by
      funext t
      rw [hW m ω t]
      rfl
    rw [hfun]
    have hsm' := hsm m ω
    apply Measurable.aestronglyMeasurable
    simp only [dotProduct]
    fun_prop
  refine joint_bound_seq P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _ _ hE
    (fun m ω ↦ (eLpNorm (fun t ↦ What m ω t) 2 (μ m ω)).toReal /
      Real.sqrt (Fintype.card (ι m))) δ _ (fun m ω hτ ↦ ?_) ?_
  · have hτ' : δ ≤ (eLpNorm (fun t ↦ What m ω t) 2 (μ m ω)).toReal /
        Real.sqrt (Fintype.card (ι m)) := hτ
    rw [Actual.eLpNorm_eq_rms (μ m ω) (s m ω) (hsm m ω) (hs m ω) _ (What m ω) (hW m ω)] at hτ'
    have hpos := pos_of_le_div _ _ _ (hsq m) hδ hτ'
    have h := power_bound_rms_ml (μ m ω) (s m ω) (Z m) (X m) (hr m) (hsm m ω) (hs m ω) (y m ω)
      (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) 0 B
      (by simpa only [zero_add, map_zero, sub_zero] using hpos)
    simp only [zero_add, map_zero, sub_zero] at h
    exact h.trans (rate_le_delta _ _ _ _ (by positivity) (by exact_mod_cast hr m) hδ hτ')
  · have hprim := rootCvm_primary_diverges P (fun m ↦ Fintype.card (ι m))
      (fun m ↦ Fintype.card_pos) μ What Wstar mfun hWm hmm cm hP1 hP2 hP3
      (Real.sqrt cm - δ) (by linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprim
      (fun _ ↦ bot_le) (fun m ↦ measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hfin : eLpNorm (fun t ↦ What m ω t) 2 (μ m ω) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rootCvm_le_ks (μ m ω) (What m ω) (hWm m ω))
    rw [div_lt_iff₀ (hsq m)] at hω
    rw [show (Real.sqrt cm - (Real.sqrt cm - δ)) * Real.sqrt (Fintype.card (ι m)) =
      δ * Real.sqrt (Fintype.card (ι m)) by ring, ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ (hsq m))).mpr hω

/-- **Corollary `cor:exact-consistency` (c), whole-line KS statistic, unconditional
form, ML or REML fit**: any offset `c` (the offset `c_F` of `F_E`); if
`r → ∞` and the excess of the primary statistic over the offset path, divided
by `√n`, is at least `δ > 0` with probability tending to one, then
`Pr(p̂ ≤ α) → 1` (`RateML.ks_offset_consistency_ml` with `joint_tendsto_one`). -/
theorem ks_offset_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (ksSeminorm σw hσb (u m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        ksSeminorm σw hσb (u m ω) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ ks_offset_consistency_ml P Z X hr σw hσb hanti hleft u y c σ G hG β ν hν hνn hσdef B hrt δ hδ hτ ε hε)

/-- **Corollary `cor:exact-consistency`, last sentence, case (c), whole-line KS statistic,
ML or REML fit**: `Pr{p̂ > 1/(B+1)} ≤ B C_T/(r δ²) + o(1)` with `C_KS = 2`; the
`o(1)` term is the probability of the complement of the offset condition
(`RateML.power_whole_line_ml`'s power bound, `joint_bound_seq`). -/
theorem ks_offset_joint_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (ksSeminorm σw hσb (u m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        ksSeminorm σw hσb (u m ω) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    ∃ o : ℕ → ℝ≥0∞, Tendsto o atTop (𝓝 0) ∧ ∀ m,
      (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
        {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (ksSeminorm σw hσb (u m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ ksSeminorm σw hσb (u m q.1) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))} ≤
        ENNReal.ofReal (B * 2 / (noiseDimension (Z m) (X m) * δ ^ 2)) + o m := by
  have hsq : ∀ m, 0 < Real.sqrt (Fintype.card (ι m) : ℝ) :=
    fun m ↦ Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  refine joint_bound_seq P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _ _ hE
    (fun m ω ↦ (ksSeminorm σw hσb (u m ω) (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        ksSeminorm σw hσb (u m ω) (c m ω)) /
      Real.sqrt (Fintype.card (ι m))) δ _ (fun m ω hτ' ↦ ?_) hτ
  have hτ'' : δ ≤ (ksSeminorm σw hσb (u m ω) (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        ksSeminorm σw hσb (u m ω) (c m ω)) /
      Real.sqrt (Fintype.card (ι m)) := hτ'
  have hpos := pos_of_le_div _ _ _ (hsq m) hδ hτ''
  have h := power_whole_line_ml (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (y m ω)
    (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) (c m ω) B
    hpos
  exact h.trans (rate_le_delta _ _ _ _ (by positivity) (by exact_mod_cast hr m) hδ hτ'')

/-- **Corollary `cor:exact-consistency` (c), grid statistic `K_n` (any grid `t`), unconditional
form, ML or REML fit**: any offset `c` (the offset `c_F` of `F_E`); if
`r → ∞` and the excess of the primary statistic over the offset path, divided
by `√n`, is at least `δ > 0` with probability tending to one, then
`Pr(p̂ ≤ α) → 1` (`RateML.grid_offset_consistency_ml` with `joint_tendsto_one`). -/
theorem grid_offset_joint (P : Measure Ω) [IsProbabilityMeasure P] {K : ℕ → Type}
    [∀ m, Fintype (K m)] [∀ m, Nonempty (K m)]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (t : ∀ m, Ω → K m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k))
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k)) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k))
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k)) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ grid_offset_consistency_ml P Z X hr σw hσb hanti hleft u y c t σ G hG β ν hν hνn hσdef B hrt δ hδ hτ ε hε)

/-- **Corollary `cor:exact-consistency`, last sentence, case (c), grid statistic `K_n` (any grid `t`),
ML or REML fit**: `Pr{p̂ > 1/(B+1)} ≤ B C_T/(r δ²) + o(1)` with `C_KS = 2`; the
`o(1)` term is the probability of the complement of the offset condition
(`RateML.power_grid_ml`'s power bound, `joint_bound_seq`). -/
theorem grid_offset_joint_bound (P : Measure Ω) [IsProbabilityMeasure P] {K : ℕ → Type}
    [∀ m, Fintype (K m)] [∀ m, Nonempty (K m)]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (t : ∀ m, Ω → K m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k))
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k)) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))}) :
    ∃ o : ℕ → ℝ≥0∞, Tendsto o atTop (𝓝 0) ∧ ∀ m,
      (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
        {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k))
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m q.1) (t m q.1 k)) (c m q.1 + x))
        (fun b ↦ draw (Z m) (X m)
          (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) (q.2 b))} ≤
        ENNReal.ofReal (B * 2 / (noiseDimension (Z m) (X m) * δ ^ 2)) + o m := by
  have hsq : ∀ m, 0 < Real.sqrt (Fintype.card (ι m) : ℝ) :=
    fun m ↦ Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  refine joint_bound_seq P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _ _ hE
    (fun m ω ↦ (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) /
      Real.sqrt (Fintype.card (ι m))) δ _ (fun m ω hτ' ↦ ?_) hτ
  have hτ'' : δ ≤ (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) /
      Real.sqrt (Fintype.card (ι m)) := hτ'
  have hpos := pos_of_le_div _ _ _ (hsq m) hδ hτ''
  have h := power_grid_ml (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (t m ω) (y m ω)
    (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) (c m ω) B
    hpos
  exact h.trans (rate_le_delta _ _ _ _ (by positivity) (by exact_mod_cast hr m) hδ hτ'')

/-- **Corollary `cor:exact-consistency` (c), root-mean-square statistic, unconditional
form, ML or REML fit**: any offset `c` (the offset `c_F` of `F_E`); if
`r → ∞` and the excess of the primary statistic over the offset path, divided
by `√n`, is at least `δ > 0` with probability tending to one, then
`Pr(p̂ ≤ α) → 1` (`RateML.rms_offset_consistency_ml` with `joint_tendsto_one`). -/
theorem rms_offset_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1))
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) (c m q.1 + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b))}) :
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
      {q : Ω × (Fin B → ι m → ℝ) | Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) (c m q.1 + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b)) ≤ α})
      atTop (𝓝 1) :=
  joint_tendsto_one P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _
    (1 / ((B:ℝ) + 1)) α (one_div_le B α hα) hE
    (fun ε hε ↦ rms_offset_consistency_ml P Z X hr μ s hsm hs y c σ G hG β ν hν hνn hσdef B hrt δ hδ hτ ε hε)

/-- **Corollary `cor:exact-consistency`, last sentence, case (c), root-mean-square statistic,
ML or REML fit**: `Pr{p̂ > 1/(B+1)} ≤ B C_T/(r δ²) + o(1)` with `C_CvM = 1`; the
`o(1)` term is the probability of the complement of the offset condition
(`RateML.power_bound_rms_ml`'s power bound, `joint_bound_seq`). -/
theorem rms_offset_joint_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (hE : ∀ m, MeasurableSet {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) (c m q.1 + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b))}) :
    ∃ o : ℕ → ℝ≥0∞, Tendsto o atTop (𝓝 0) ∧ ∀ m,
      (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))))
        {q : Ω × (Fin B → ι m → ℝ) | 1 / ((B:ℝ) + 1) < Consistency.mcPValue B
        (rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1)
          (c m q.1 + (σ m q.1)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m q.1)))
        (fun x ↦ rmsSeminorm (μ m q.1) (s m q.1) (hsm m q.1) (hs m q.1) (c m q.1 + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m q.1)‖ / σ m q.1) /
          ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ q.2 b)‖) •
            (noiseProjection (Z m) (X m) *ᵥ q.2 b))} ≤
        ENNReal.ofReal (B * 1 / (noiseDimension (Z m) (X m) * δ ^ 2)) + o m := by
  have hsq : ∀ m, 0 < Real.sqrt (Fintype.card (ι m) : ℝ) :=
    fun m ↦ Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  refine joint_bound_seq P (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) _ _ hE
    (fun m ω ↦ (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) /
      Real.sqrt (Fintype.card (ι m))) δ _ (fun m ω hτ' ↦ ?_) hτ
  have hτ'' : δ ≤ (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) /
      Real.sqrt (Fintype.card (ι m)) := hτ'
  have hpos := pos_of_le_div _ _ _ (hsq m) hδ hτ''
  have h := power_bound_rms_ml (μ m ω) (s m ω) (Z m) (X m) (hr m) (hsm m ω) (hs m ω) (y m ω)
    (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) (c m ω) B
    hpos
  exact h.trans (rate_le_delta _ _ _ _ (by positivity) (by exact_mod_cast hr m) hδ hτ'')

end RateJoint
end EP

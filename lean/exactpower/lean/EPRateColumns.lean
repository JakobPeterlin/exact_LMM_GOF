import EPRateJoint

/-! **The minimum-`p` sentence of Theorem `thm:consistency-main` with a
root-CvM or grid detecting column.**

`Actual.minp_rate` and `RateML.minp_rate_ml` take the measurability and
second-moment properties `hmeas`, `hmom` of the detecting column as
hypotheses; `Actual.ks_column` proves them for a whole-line KS column.  Here:

* `rms_column`: the same for a root-mean-square column, `C_CvM = 1`
  (`rms_moment_le`);
* `grid_column`: the same for a KS column on a finite grid (`K_n`),
  `C_KS = 2` (`OrderedKS.grid_moment`);
* `minp_rate_rms_ml`, `minp_rate_grid_ml`: the conditional statement for an
  ML or REML fit, with no moment hypothesis;
* `minp_ks_joint`, `minp_rms_joint`, `minp_grid_joint`: the printed
  unconditional form `Pr(p̂_min ≤ α) → 1` when `J ≤ α(B+1)`
  (`RateJoint.minp_joint`). -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace EP
namespace RateColumns

open ResidualProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels BoundedProcesses
open RateML RateJoint

section Columns

variable {ι₀ κ₀ p₀ : Type*} [Fintype ι₀] [Nonempty ι₀] [DecidableEq ι₀]
  [Fintype κ₀] [DecidableEq κ₀] [Fintype p₀] [DecidableEq p₀]

/-- The measurability and second-moment hypotheses of `power_bound_minp` hold
for a root-mean-square column with `C = 1` (`rms_moment_le`). -/
theorem rms_column (Z : Matrix ι₀ κ₀ ℝ) (X : Matrix ι₀ p₀ ℝ) (hr : 0 < noiseDimension Z X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ → ι₀ → ℝ) (hsm : Measurable s)
    (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1) :
    (∀ a, Measurable (fun ξ ↦ rmsSeminorm μ s hsm hs (draw Z X a ξ))) ∧
    ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (rmsSeminorm μ s hsm hs (draw Z X a ξ) ^ 2)
        ∂(standardNormalLaw ι₀) ≤ ENNReal.ofReal (1 * (a ^ 2 / noiseDimension Z X)) := by
  have hmeas : ∀ a, Measurable (fun ξ ↦ rmsSeminorm μ s hsm hs (draw Z X a ξ)) := by
    intro a
    have hF : Measurable (Function.uncurry fun (ξ : ι₀ → ℝ) (t : ℝ) ↦
        ((Real.sqrt (Fintype.card ι₀))⁻¹ * (s t ⬝ᵥ ((a /
          ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2) := by
      simp only [Function.uncurry_def, dotProduct]
      fun_prop
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sqrt
  refine ⟨hmeas, fun a _ ↦ ?_⟩
  have hTsq : ∀ m, rmsSeminorm μ s hsm hs m ^ 2 =
      ∫ t, ((Real.sqrt (Fintype.card ι₀))⁻¹ * (s t ⬝ᵥ m)) ^ 2 ∂μ :=
    fun m ↦ Real.sq_sqrt (integral_nonneg (fun t ↦ sq_nonneg _))
  simp only [hTsq, one_mul]
  exact rms_moment_le Z X hr a μ s hsm hs

/-- The measurability and second-moment hypotheses of `power_bound_minp` hold
for a KS column on a finite grid of thresholds with `C = 2`
(`OrderedKS.grid_moment`). -/
theorem grid_column {K : Type} [Fintype K] [Nonempty K]
    (Z : Matrix ι₀ κ₀ ℝ) (X : Matrix ι₀ p₀ ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι₀ → ℝ) (t : K → ℝ) :
    (∀ a, Measurable (fun ξ ↦ finiteSeminorm (fun k ↦ weightVec σw u (t k)) (draw Z X a ξ))) ∧
    ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal
        (finiteSeminorm (fun k ↦ weightVec σw u (t k)) (draw Z X a ξ) ^ 2)
        ∂(standardNormalLaw ι₀) ≤ ENNReal.ofReal (2 * (a ^ 2 / noiseDimension Z X)) := by
  have hmeas : ∀ a, Measurable
      (fun ξ ↦ finiteSeminorm (fun k ↦ weightVec σw u (t k)) (draw Z X a ξ)) := by
    intro a
    have : (fun ξ ↦ finiteSeminorm (fun k ↦ weightVec σw u (t k)) (draw Z X a ξ)) =
        univ.sup' univ_nonempty (fun k ξ ↦ |pathVal (weightVec σw u (t k)) (draw Z X a ξ)|) := by
      funext ξ
      rw [finiteSeminorm_apply, Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' _ (fun k _ ↦ draw_measurable Z X a (weightVec σw u (t k)))
  refine ⟨hmeas, fun a ha ↦ ?_⟩
  refine lintegral_sq_le _ _ (hmeas a) a (fun ξ ↦ apply_nonneg _ _) (fun ξ ↦ ?_) _
    (OrderedKS.grid_moment Z X hr σw hσb hanti hleft u t a ha)
  rw [finiteSeminorm_apply]
  exact Finset.sup'_le _ _
    (fun k _ ↦ abs_pathVal_draw_le Z X (weightVec σw u (t k)) (fun i ↦ hσb _) a ha ξ)

end Columns

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ p : ℕ → Type*} [∀ m, Fintype (ι m)] [∀ m, Nonempty (ι m)]
  [∀ m, DecidableEq (ι m)] [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)]
  [∀ m, Fintype (p m)] [∀ m, DecidableEq (p m)]

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, root-CvM detecting
column, ML or REML fit** (`RateML.minp_rate_ml` with `rms_column`, `C = 1`). -/
theorem minp_rate_rms_ml (P : Measure Ω) {J : Type*} [Fintype J] [Nonempty J]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (T : ∀ m, Ω → J → Seminorm ℝ (ι m → ℝ)) (c : ∀ m, Ω → J → ι m → ℝ) (j₀ : J)
    (hT : ∀ m ω, T m ω j₀ = rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω))
    (y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ)
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (T m ω j₀ (c m ω j₀ + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        T m ω j₀ (c m ω j₀)) 0 / Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs |
        (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
          (fun j ↦ T m ω j (c m ω j + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)),
            fun b j ↦ T m ω j (c m ω j + draw (Z m) (X m)
              (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) (ξs b)))}})
      atTop (𝓝 0) :=
  minp_rate_ml P Z X hr T c j₀ 1 zero_le_one
    (fun m ω a ↦ by
      rw [hT m ω]
      exact (rms_column (Z m) (X m) (hr m) (μ m ω) (s m ω) (hsm m ω) (hs m ω)).1 a)
    (fun m ω a ha ↦ by
      rw [hT m ω]
      exact (rms_column (Z m) (X m) (hr m) (μ m ω) (s m ω) (hsm m ω) (hs m ω)).2 a ha)
    y σ G hG β ν hν hνn hσdef B hρ ε hε

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, grid (`K_n`)
detecting column, ML or REML fit** (`RateML.minp_rate_ml` with `grid_column`,
`C = 2`). -/
theorem minp_rate_grid_ml (P : Measure Ω) {J : Type*} [Fintype J] [Nonempty J]
    {K : ℕ → Type} [∀ m, Fintype (K m)] [∀ m, Nonempty (K m)]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ∀ m, Ω → ι m → ℝ)
    (t : ∀ m, Ω → K m → ℝ)
    (T : ∀ m, Ω → J → Seminorm ℝ (ι m → ℝ)) (c : ∀ m, Ω → J → ι m → ℝ) (j₀ : J)
    (hT : ∀ m ω, T m ω j₀ = finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)))
    (y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ)
    (G : ∀ m, Ω → Matrix (κ m) (κ m) ℝ) (hG : ∀ m ω, (G m ω).PosSemidef)
    (β : ∀ m, Ω → p m → ℝ) (ν : ℕ → Ω → ℝ) (hν : ∀ m ω, 0 < ν m ω)
    (hνn : ∀ m ω, ν m ω ≤ Fintype.card (ι m))
    (hσdef : ∀ m ω, σ m ω = profiledSigma (Z m) (X m) (G m ω) (β m ω) (y m ω) (ν m ω))
    (B : ℕ)
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (T m ω j₀ (c m ω j₀ + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        T m ω j₀ (c m ω j₀)) 0 / Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs |
        (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
          (fun j ↦ T m ω j (c m ω j + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)),
            fun b j ↦ T m ω j (c m ω j + draw (Z m) (X m)
              (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) (ξs b)))}})
      atTop (𝓝 0) :=
  minp_rate_ml P Z X hr T c j₀ 2 (by norm_num)
    (fun m ω a ↦ by
      rw [hT m ω]
      exact (grid_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (t m ω)).1 a)
    (fun m ω a ha ↦ by
      rw [hT m ω]
      exact (grid_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (t m ω)).2 a ha)
    y σ G hG β ν hν hνn hσdef B hρ ε hε

/-! ### Unconditional form of the minimum-`p` sentence -/

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, unconditional form,
whole-line KS detecting column, ML or REML fit**: if the column `j₀` has
`r τ² → ∞` in probability and `J ≤ α(B+1)`, then `Pr(p̂_min ≤ α) → 1`
(`RateJoint.minp_joint` with `Actual.ks_column`). -/
theorem minp_ks_joint (P : Measure Ω) [IsProbabilityMeasure P] {J : Type*} [Fintype J]
    [Nonempty J]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ∀ m, Ω → ι m → ℝ)
    (T : ∀ m, Ω → J → Seminorm ℝ (ι m → ℝ)) (c : ∀ m, Ω → J → ι m → ℝ) (j₀ : J)
    (hT : ∀ m ω, T m ω j₀ = ksSeminorm σw hσb (u m ω))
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
  minp_joint P Z X hr T c j₀ 2 (by norm_num)
    (fun m ω a ↦ by
      rw [hT m ω]
      exact (Actual.ks_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω)).1 a)
    (fun m ω a ha ↦ by
      rw [hT m ω]
      exact (Actual.ks_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω)).2 a ha)
    y σ G hG β ν hν hνn hσdef B α hα hρ hE

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, unconditional form,
root-CvM detecting column, ML or REML fit** (`RateJoint.minp_joint` with
`rms_column`). -/
theorem minp_rms_joint (P : Measure Ω) [IsProbabilityMeasure P] {J : Type*} [Fintype J]
    [Nonempty J]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (T : ∀ m, Ω → J → Seminorm ℝ (ι m → ℝ)) (c : ∀ m, Ω → J → ι m → ℝ) (j₀ : J)
    (hT : ∀ m ω, T m ω j₀ = rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω))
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
  minp_joint P Z X hr T c j₀ 1 zero_le_one
    (fun m ω a ↦ by
      rw [hT m ω]
      exact (rms_column (Z m) (X m) (hr m) (μ m ω) (s m ω) (hsm m ω) (hs m ω)).1 a)
    (fun m ω a ha ↦ by
      rw [hT m ω]
      exact (rms_column (Z m) (X m) (hr m) (μ m ω) (s m ω) (hsm m ω) (hs m ω)).2 a ha)
    y σ G hG β ν hν hνn hσdef B α hα hρ hE

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, unconditional form,
grid (`K_n`) detecting column, ML or REML fit** (`RateJoint.minp_joint` with
`grid_column`). -/
theorem minp_grid_joint (P : Measure Ω) [IsProbabilityMeasure P] {J : Type*} [Fintype J]
    [Nonempty J]
    {K : ℕ → Type} [∀ m, Fintype (K m)] [∀ m, Nonempty (K m)]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ∀ m, Ω → ι m → ℝ)
    (t : ∀ m, Ω → K m → ℝ)
    (T : ∀ m, Ω → J → Seminorm ℝ (ι m → ℝ)) (c : ∀ m, Ω → J → ι m → ℝ) (j₀ : J)
    (hT : ∀ m ω, T m ω j₀ = finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)))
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
  minp_joint P Z X hr T c j₀ 2 (by norm_num)
    (fun m ω a ↦ by
      rw [hT m ω]
      exact (grid_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (t m ω)).1 a)
    (fun m ω a ha ↦ by
      rw [hT m ω]
      exact (grid_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (t m ω)).2 a ha)
    y σ G hG β ν hν hνn hσdef B α hα hρ hE

end RateColumns
end EP

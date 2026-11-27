import EPActual

/-! **Theorem `thm:consistency-main` and Corollary `cor:exact-consistency`
for an ML or REML fit, with no variance hypothesis.**

The power bounds `OrderedKS.power_whole_line`, `OrderedKS.power_grid`,
`power_bound_rms`, `power_bound_minp` and the theorems of module `EPActual`
take `σ̂ > 0` and `σ̂² ≥ ‖R y‖²/n` as hypotheses.  The printed statements
instead say that `σ̂` is computed from an ML or REML fit.  Here `σ̂` is the
profiled value `σ̂² = ν⁻¹ (y − Xβ)ᵀ V⁻¹ (y − Xβ)` with `V = I + Z G Zᵀ`,
`G` positive semidefinite, any coefficient vector `β` and any divisor
`0 < ν ≤ n` (`ν = n` for ML, `ν = n − p` for REML, `ml_divisor`,
`reml_divisor`); the defining equation is hypothesis `hσdef`.

* `profiledSigma_sq_ge`: `σ̂² ≥ ‖R y‖²/n` (`profiled_sigma_ge`);
* `sigma_pos_of_gap`: `σ̂ > 0` whenever the gap `Δ` of the power bound is
  positive (if `σ̂ = 0` then `σ̂⁻¹ = 0` in Lean, `z₀ = 0` and `Δ = 0`), so
  no positivity hypothesis is needed;
* `power_whole_line_ml`, `power_grid_ml`, `power_bound_rms_ml`,
  `power_bound_minp_ml`: the four power bounds;
* the `_ml` versions of every theorem of `EPActual`. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace EP
namespace RateML

open ResidualProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels BoundedProcesses

section Single

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- The profiled error standard deviation of an ML or REML fit:
`σ̂ = {ν⁻¹ (y − Xβ)ᵀ V⁻¹ (y − Xβ)}^{1/2}` with `V = I + Z G Zᵀ`. -/
noncomputable def profiledSigma (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (β : p → ℝ) (y : ι → ℝ) (ν : ℝ) : ℝ :=
  Real.sqrt (((y - X *ᵥ β) ⬝ᵥ ((ProjectedLikelihood.covariance Z G 1)⁻¹ *ᵥ (y - X *ᵥ β))) / ν)

omit [Fintype κ] [Fintype p] [DecidableEq ι] [DecidableEq κ] [DecidableEq p] in
/-- The ML divisor `ν = n` is admissible. -/
theorem ml_divisor [Nonempty ι] :
    (0:ℝ) < Fintype.card ι ∧ (Fintype.card ι : ℝ) ≤ Fintype.card ι :=
  ⟨by exact_mod_cast Fintype.card_pos, le_rfl⟩

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq p] in
/-- The REML divisor `ν = n − p` is admissible when `p < n`. -/
theorem reml_divisor (h : Fintype.card p < Fintype.card ι) :
    (0:ℝ) < (Fintype.card ι : ℝ) - Fintype.card p ∧
      (Fintype.card ι : ℝ) - Fintype.card p ≤ Fintype.card ι := by
  have h' : (Fintype.card p : ℝ) < Fintype.card ι := by exact_mod_cast h
  exact ⟨by linarith, by linarith [(Nat.cast_nonneg (Fintype.card p) : (0:ℝ) ≤ _)]⟩

/-- The variance condition of the power bounds for the profiled value. -/
theorem profiledSigma_sq_ge (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (hG : G.PosSemidef) (β : p → ℝ) (y : ι → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hνn : ν ≤ Fintype.card ι) :
    ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤
      profiledSigma Z X G β y ν ^ 2 := by
  have h := profiled_variance_ge Z X G hG β y ν hν hνn
  have hs := PredictionMatrices.sqNorm_nonneg (noiseProjection Z X *ᵥ y)
  have hnn : 0 ≤ ((y - X *ᵥ β) ⬝ᵥ ((ProjectedLikelihood.covariance Z G 1)⁻¹ *ᵥ
      (y - X *ᵥ β))) / ν := le_trans (div_nonneg hs (Nat.cast_nonneg _)) h
  exact profiled_sigma_ge Z X G hG β y ν hν hνn _ (Real.sq_sqrt hnn)

/-- A positive gap `T(c + σ⁻¹ v) − T(c)` forces `σ > 0` for `σ ≥ 0`. -/
theorem sigma_pos_of_gap {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Seminorm ℝ E)
    (c v : E) (σ : ℝ) (h0 : 0 ≤ σ) (hΔ : 0 < T (c + σ⁻¹ • v) - T c) : 0 < σ := by
  rcases h0.lt_or_eq with h | h
  · exact h
  · subst h
    simp at hΔ

/-- **Theorem `thm:consistency-main`, display, whole-line KS statistic, ML or
REML fit.**  `OrderedKS.power_whole_line` with `σ̂` the profiled value
(`profiledSigma_sq_ge`, `sigma_pos_of_gap`). -/
theorem power_whole_line_ml [Nonempty ι]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ) (y : ι → ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (β : p → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hνn : ν ≤ Fintype.card ι) (σ : ℝ) (hσdef : σ = profiledSigma Z X G β y ν)
    (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - ksSeminorm σw hσb u c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ ksSeminorm σw hσb u (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (B * 2 / (noiseDimension Z X *
        ((ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - ksSeminorm σw hσb u c) /
          Real.sqrt (Fintype.card ι)) ^ 2)) := by
  subst hσdef
  exact OrderedKS.power_whole_line Z X hr σw hσb hanti hleft u y _
    (sigma_pos_of_gap _ c _ _ (Real.sqrt_nonneg _) hΔ)
    (profiledSigma_sq_ge Z X G hG β y ν hν hνn) c B hΔ

/-- **Theorem `thm:consistency-main`, display, KS statistic on a finite grid
(`K_n`), ML or REML fit.**  `OrderedKS.power_grid` with the profiled `σ̂`. -/
theorem power_grid_ml [Nonempty ι] {K : Type} [Fintype K] [Nonempty K]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hs : ∀ v, 0 ≤ σw v ∧ σw v ≤ 1) (hm : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u : ι → ℝ) (t : K → ℝ) (y : ι → ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (β : p → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hνn : ν ≤ Fintype.card ι) (σ : ℝ) (hσdef : σ = profiledSigma Z X G β y ν)
    (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < finiteSeminorm (fun k ↦ weightVec σw u (t k)) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) -
      finiteSeminorm (fun k ↦ weightVec σw u (t k)) c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B
        (finiteSeminorm (fun k ↦ weightVec σw u (t k)) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw u (t k)) (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (B * 2 / (noiseDimension Z X *
        ((finiteSeminorm (fun k ↦ weightVec σw u (t k)) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) -
          finiteSeminorm (fun k ↦ weightVec σw u (t k)) c) / Real.sqrt (Fintype.card ι)) ^ 2)) := by
  subst hσdef
  exact OrderedKS.power_grid Z X hr σw hs hm hleft u t y _
    (sigma_pos_of_gap _ c _ _ (Real.sqrt_nonneg _) hΔ)
    (profiledSigma_sq_ge Z X G hG β y ν hν hνn) c B hΔ

/-- **Theorem `thm:consistency-main`, display, root-mean-square statistic,
ML or REML fit.**  `power_bound_rms` with the profiled `σ̂`. -/
theorem power_bound_rms_ml [Nonempty ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ → ι → ℝ) (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (hsm : Measurable s) (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1)
    (y : ι → ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (β : p → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hνn : ν ≤ Fintype.card ι) (σ : ℝ) (hσdef : σ = profiledSigma Z X G β y ν)
    (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < rmsSeminorm μ s hsm hs (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) -
      rmsSeminorm μ s hsm hs c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (rmsSeminorm μ s hsm hs (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ rmsSeminorm μ s hsm hs (c + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) /
          ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξs b)‖) • (noiseProjection Z X *ᵥ ξs b))} ≤
      ENNReal.ofReal (B * 1 / (noiseDimension Z X *
        ((rmsSeminorm μ s hsm hs (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) -
          rmsSeminorm μ s hsm hs c) / Real.sqrt (Fintype.card ι)) ^ 2)) := by
  subst hσdef
  exact power_bound_rms μ s Z X hr hsm hs y _
    (sigma_pos_of_gap _ c _ _ (Real.sqrt_nonneg _) hΔ)
    (profiledSigma_sq_ge Z X G hG β y ν hν hνn) c B hΔ

/-- **Theorem `thm:consistency-main`, minimum-`p` rule, ML or REML fit.**
`power_bound_minp` with the profiled `σ̂`. -/
theorem power_bound_minp_ml [Nonempty ι] {J : Type*} [Fintype J] [Nonempty J]
    (T : J → Seminorm ℝ (ι → ℝ)) (c : J → ι → ℝ) (j₀ : J) (C : ℝ) (hC : 0 ≤ C)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (hmeas : ∀ a, Measurable (fun ξ ↦ T j₀ (draw Z X a ξ)))
    (hmom : ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (T j₀ (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (C * (a ^ 2 / noiseDimension Z X)))
    (y : ι → ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (β : p → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hνn : ν ≤ Fintype.card ι) (σ : ℝ) (hσdef : σ = profiledSigma Z X G β y ν) (B : ℕ)
    (hΔ : 0 < T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
      (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
        (fun j ↦ T j (c j + σ⁻¹ • (noiseProjection Z X *ᵥ y)),
          fun b j ↦ T j (c j + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)))} ≤
      ENNReal.ofReal (B * C / (noiseDimension Z X *
        ((T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) /
          Real.sqrt (Fintype.card ι)) ^ 2)) := by
  subst hσdef
  exact power_bound_minp T c j₀ C hC Z X hr hmeas hmom y _
    (sigma_pos_of_gap _ (c j₀) _ _ (Real.sqrt_nonneg _) hΔ)
    (profiledSigma_sq_ge Z X G hG β y ν hν hνn) B hΔ

end Single

/-! ### The theorems of `EPActual` for an ML or REML fit -/

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ p : ℕ → Type*} [∀ m, Fintype (ι m)] [∀ m, Nonempty (ι m)]
  [∀ m, DecidableEq (ι m)] [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)]
  [∀ m, Fintype (p m)] [∀ m, DecidableEq (p m)]

/-- **Theorem `thm:consistency-main`, last sentence, whole-line KS statistic,
ML or REML fit** (`Actual.ks_rate` with `power_whole_line_ml`). -/
theorem ks_rate_ml (P : Measure Ω)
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
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (ksSeminorm σw hσb (u m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        ksSeminorm σw hσb (u m ω) (c m ω)) 0 /
        Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (ksSeminorm σw hσb (u m ω)
            (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ ksSeminorm σw hσb (u m ω) (c m ω + x))
          (fun b ↦ draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) (ξs b))}})
      atTop (𝓝 0) := by
  refine Actual.rate_of_power P ((B:ℝ) * 2) (by positivity)
    (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) (fun m ↦ (Fintype.card (ι m) : ℝ))
    (fun m ω ↦ ksSeminorm σw hσb (u m ω)
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
      ksSeminorm σw hσb (u m ω) (c m ω)) _ ?_ hρ ε hε
  intro m ω hΔ
  exact power_whole_line_ml (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (y m ω)
    (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) (c m ω) B hΔ

/-- **Theorem `thm:consistency-main`, last sentence, grid statistic `K_n`,
ML or REML fit** (`Actual.grid_rate` with `power_grid_ml`). -/
theorem grid_rate_ml (P : Measure Ω) {K : ℕ → Type} [∀ m, Fintype (K m)] [∀ m, Nonempty (K m)]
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
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) 0 /
        Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
            (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω + x))
          (fun b ↦ draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) (ξs b))}})
      atTop (𝓝 0) := by
  refine Actual.rate_of_power P ((B:ℝ) * 2) (by positivity)
    (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) (fun m ↦ (Fintype.card (ι m) : ℝ))
    (fun m ω ↦ finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
      finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) _ ?_ hρ ε hε
  intro m ω hΔ
  exact power_grid_ml (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (t m ω) (y m ω)
    (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) (c m ω) B hΔ

/-- **Theorem `thm:consistency-main`, last sentence, root-mean-square
statistic, ML or REML fit** (`Actual.rms_rate` with `power_bound_rms_ml`). -/
theorem rms_rate_ml (P : Measure Ω)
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
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | (noiseDimension (Z m) (X m) : ℝ) *
      (max (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) 0 /
        Real.sqrt (Fintype.card (ι m))) ^ 2 < M}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
            (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω + x))
          (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) /
            ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ ξs b)‖) •
              (noiseProjection (Z m) (X m) *ᵥ ξs b))}})
      atTop (𝓝 0) := by
  refine Actual.rate_of_power P ((B:ℝ) * 1) (by positivity)
    (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) (fun m ↦ (Fintype.card (ι m) : ℝ))
    (fun m ω ↦ rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
      rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) _ ?_ hρ ε hε
  intro m ω hΔ
  exact power_bound_rms_ml (μ m ω) (s m ω) (Z m) (X m) (hr m) (hsm m ω) (hs m ω) (y m ω)
    (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) (c m ω) B hΔ

/-- **Corollary `cor:exact-consistency` (a), whole-line KS statistic, ML or
REML fit** (`Actual.ks_consistency` with `power_whole_line_ml`). -/
theorem ks_consistency_ml (P : Measure Ω)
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
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (ksSeminorm σw hσb (u m ω) ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ ksSeminorm σw hσb (u m ω) x)
          (fun b ↦ draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) (ξs b))}})
      atTop (𝓝 0) := by
  refine exact_consistency_ks P (fun m ↦ Fintype.card (ι m)) (fun m ↦ Fintype.card_pos)
    What Wstar mfun tn cm hc hP1 hP2 hP3 _ hrt ((B:ℝ) * 2) (by positivity) _ ?_ ε hε
  intro m ω hpos
  have hn := Actual.norm_eq_ks σw hσb (u m ω)
    ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) (What m ω) (hW m ω)
  rw [hn] at hpos ⊢
  have h := power_whole_line_ml (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (y m ω)
    (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) 0 B
    (by simpa only [zero_add, map_zero, sub_zero] using hpos)
  simpa only [zero_add, map_zero, sub_zero] using h

/-- **Corollary `cor:exact-consistency` (a), grid statistic `K_n` on the
fitted grid, ML or REML fit** (`Actual.grid_consistency` with
`power_grid_ml`); (P1-G) is hypothesis `hG1`. -/
theorem grid_consistency_ml (P : Measure Ω)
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
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (grid m ω k))
            ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m ω) (grid m ω k)) x)
          (fun b ↦ draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) (ξs b))}})
      atTop (𝓝 0) := by
  have : ∀ m, Nonempty (Fin (Fintype.card (ι m))) :=
    fun m ↦ Fin.pos_iff_nonempty.mp Fintype.card_pos
  refine exact_consistency_grid P (fun m ↦ Fintype.card (ι m)) (fun m ↦ Fintype.card_pos)
    What Wstar mfun tn grid index cm hc hP1 hP2 hP3 hG1 _ hrt ((B:ℝ) * 2) (by positivity) _ ?_
    ε hε
  intro m ω hpos
  have hn := Actual.norm_grid_eq σw (u m ω)
    ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) (What m ω) (hW m ω) (grid m ω)
  rw [hn] at hpos ⊢
  have h := power_grid_ml (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (grid m ω)
    (y m ω) (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) 0 B
    (by simpa only [zero_add, map_zero, sub_zero] using hpos)
  simpa only [zero_add, map_zero, sub_zero] using h

/-- **Corollary `cor:exact-consistency` (b), root-CvM statistic, ML or REML
fit** (`Actual.rms_consistency` with `power_bound_rms_ml`). -/
theorem rms_consistency_ml (P : Measure Ω)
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
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
            ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) x)
          (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) /
            ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ ξs b)‖) •
              (noiseProjection (Z m) (X m) *ᵥ ξs b))}})
      atTop (𝓝 0) := by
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
  refine exact_consistency_rootCvm P (fun m ↦ Fintype.card (ι m)) (fun m ↦ Fintype.card_pos)
    μ What Wstar mfun hWm hmm cm hP1 hP2 hP3 δ hδ hδc _ hrt ((B:ℝ) * 1) (by positivity) _ ?_
    ε hε
  intro m ω hδle
  have hn := Actual.eLpNorm_eq_rms (μ m ω) (s m ω) (hsm m ω) (hs m ω)
    ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) (What m ω) (hW m ω)
  rw [hn] at hδle ⊢
  have hsqrt : 0 < Real.sqrt ((Fintype.card (ι m) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (Fintype.card_pos (α := ι m)))
  have hpos : 0 < rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) := by
    have : 0 < rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
        ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) /
        Real.sqrt ((Fintype.card (ι m) : ℕ) : ℝ) := lt_of_lt_of_le hδ hδle
    exact (div_pos_iff_of_pos_right hsqrt).mp this
  have h := power_bound_rms_ml (μ m ω) (s m ω) (Z m) (X m) (hr m) (hsm m ω) (hs m ω) (y m ω)
    (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) 0 B
    (by simpa only [zero_add, map_zero, sub_zero] using hpos)
  simpa only [zero_add, map_zero, sub_zero] using h

/-- **Corollary `cor:exact-consistency` (c), whole-line KS statistic, ML or
REML fit** (`ks_rate_ml` with `Actual.rho_of_bound`). -/
theorem ks_offset_consistency_ml (P : Measure Ω)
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
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (ksSeminorm σw hσb (u m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        ksSeminorm σw hσb (u m ω) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (ksSeminorm σw hσb (u m ω)
            (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ ksSeminorm σw hσb (u m ω) (c m ω + x))
          (fun b ↦ draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) (ξs b))}})
      atTop (𝓝 0) :=
  ks_rate_ml P Z X hr σw hσb hanti hleft u y c σ G hG β ν hν hνn hσdef B
    (Actual.rho_of_bound P _ (fun m ↦ (Fintype.card (ι m) : ℝ)) hrt δ hδ _ hτ) ε hε

/-- **Corollary `cor:exact-consistency` (c), grid statistic `K_n`, ML or REML
fit**: any offset `c` (the offset `c_F` of `F_E`) and any grid `t`; if
`r → ∞` and the excess of the primary grid statistic over the offset path,
divided by `√n`, is at least `δ > 0` with probability tending to one, the
conditional probability of `{p̂ > 1/(B+1)}` tends to zero in probability
(`grid_rate_ml` with `Actual.rho_of_bound`). -/
theorem grid_offset_consistency_ml (P : Measure Ω) {K : ℕ → Type} [∀ m, Fintype (K m)]
    [∀ m, Nonempty (K m)]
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
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
            (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω + x))
          (fun b ↦ draw (Z m) (X m)
            (‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) (ξs b))}})
      atTop (𝓝 0) :=
  grid_rate_ml P Z X hr σw hσb hanti hleft u y c t σ G hG β ν hν hνn hσdef B
    (Actual.rho_of_bound P _ (fun m ↦ (Fintype.card (ι m) : ℝ)) hrt δ hδ _ hτ) ε hε

/-- **Corollary `cor:exact-consistency` (c), root-mean-square statistic, ML or
REML fit** (`rms_rate_ml` with `Actual.rho_of_bound`). -/
theorem rms_offset_consistency_ml (P : Measure Ω)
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
    (hrt : Tendsto (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) atTop atTop)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : Tendsto (fun m ↦ P {ω | (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
          (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
        rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) /
        Real.sqrt (Fintype.card (ι m)) < δ}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (ι m))) {ξs | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B
          (rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
            (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
          (fun x ↦ rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω + x))
          (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ / σ m ω) /
            ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ ξs b)‖) •
              (noiseProjection (Z m) (X m) *ᵥ ξs b))}})
      atTop (𝓝 0) :=
  rms_rate_ml P Z X hr μ s hsm hs y c σ G hG β ν hν hνn hσdef B
    (Actual.rho_of_bound P _ (fun m ↦ (Fintype.card (ι m) : ℝ)) hrt δ hδ _ hτ) ε hε

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, ML or REML fit**
(`Actual.minp_rate` with `power_bound_minp_ml`); the detecting column `j₀`
has the measurability and moment properties `hmeas`, `hmom`, which
`Actual.ks_column`, `RateColumns.rms_column` and `RateColumns.grid_column`
supply for the three statistics of the paper. -/
theorem minp_rate_ml (P : Measure Ω) {J : Type*} [Fintype J] [Nonempty J]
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
      atTop (𝓝 0) := by
  refine Actual.rate_of_power P ((B:ℝ) * C) (mul_nonneg (Nat.cast_nonneg B) hC)
    (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) (fun m ↦ (Fintype.card (ι m) : ℝ))
    (fun m ω ↦ T m ω j₀ (c m ω j₀ + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
      T m ω j₀ (c m ω j₀)) _ ?_ hρ ε hε
  intro m ω hΔ
  exact power_bound_minp_ml (T m ω) (c m ω) j₀ C hC (Z m) (X m) (hr m) (hmeas m ω) (hmom m ω)
    (y m ω) (G m ω) (hG m ω) (β m ω) (ν m ω) (hν m ω) (hνn m ω) (σ m ω) (hσdef m ω) B hΔ

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, whole-line KS
detecting column, ML or REML fit** (`minp_rate_ml` with `Actual.ks_column`). -/
theorem minp_rate_ks_ml (P : Measure Ω) {J : Type*} [Fintype J] [Nonempty J]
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
      exact (Actual.ks_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω)).1 a)
    (fun m ω a ha ↦ by
      rw [hT m ω]
      exact (Actual.ks_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω)).2 a ha)
    y σ G hG β ν hν hνn hσdef B hρ ε hε

end RateML
end EP

import EPRateMoment

/-! **Theorem `thm:exact-power` (i) and (iii) for the actual rotations.**

`exact_power_i` and `exact_power_iii` (module `EPPower`) are stated for
abstract draws and take the second-moment bound `E T(z_b)² ≤ M` as the
hypothesis `hM`.  Here the draws are the actual rotations
`z_b = ‖z₀‖ Rξ_b/‖Rξ_b‖`, `‖z₀‖ = ‖R y‖/σ̂` (`draw Z X (‖R y‖/σ̂)`), with
independent standard Gaussian `ξ_b`, and `hM` is discharged with
`M = C_T d²`, `d² = ‖z₀‖²/r`, by the moment lemmas:

* `draws_props`: measurability and second moments of the `B` draws under
  the product law, from those of one draw;
* `power_i_of_column`, `power_i_ks`, `power_i_grid`, `power_i_rms`: part (i),
  `P(T_b ≥ T_0) ≤ C_T d²/Δ²` for every `b` and
  `P{p̂ > 1/(B+1)} ≤ B C_T d²/Δ²`, for any seminorm statistic with a second
  moment bound, and for the whole-line KS (`C = 2`, `Actual.ks_column`), grid
  KS (`C = 2`, `RateColumns.grid_column`) and root-mean-square (`C = 1`,
  `RateColumns.rms_column`) statistics;
* `power_iii_of_column`, `power_iii_ks`, `power_iii_grid`, `power_iii_rms`:
  part (iii) in the form of (i): for the minimum-`p` rule over `J` columns,
  `P{p̂_min > J/(B+1)} ≤ B C_T d²/Δ²` for the detecting column
  (`exact_power_iii` with `reach_union_le`).

The fit enters only through `σ̂ > 0` (the setting of the theorem); no
variance condition is used in (i) and (iii). -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace EP
namespace RatePower

open ResidualProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels

variable {ι κ p : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype p] [DecidableEq p]

/-- The `B` actual draws `z_b = draw Z X a ξ_b` under the product law: the
statistic of each is measurable, with second moment at most `C a²/r`, when
this holds for one draw. -/
theorem draws_props (T : Seminorm ℝ (ι → ℝ)) (C : ℝ) (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hmeas : ∀ a, Measurable (fun ξ ↦ T (draw Z X a ξ)))
    (hmom : ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (T (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (C * (a ^ 2 / noiseDimension Z X)))
    (a : ℝ) (ha : 0 ≤ a) (B : ℕ) :
    (∀ b : Fin B, AEMeasurable (fun ξs : Fin B → ι → ℝ ↦ T (draw Z X a (ξs b)))
      (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))) ∧
    ∀ b : Fin B, ∫⁻ ξs, ENNReal.ofReal (T (draw Z X a (ξs b)) ^ 2)
      ∂(Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) ≤
        ENNReal.ofReal (C * (a ^ 2 / noiseDimension Z X)) := by
  refine ⟨fun b ↦ ((hmeas a).comp (measurable_pi_apply b)).aemeasurable, fun b ↦ ?_⟩
  have hmp := measurePreserving_eval (fun _ : Fin B ↦ standardNormalLaw ι) b
  have hf : Measurable (fun ξ : ι → ℝ ↦ ENNReal.ofReal (T (draw Z X a ξ) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hmeas a).pow_const 2)
  exact le_of_eq_of_le (hmp.lintegral_comp hf) (hmom a ha)

/-- **Theorem `thm:exact-power` (i) for the actual rotations**, any seminorm
statistic whose value at one draw is measurable with second moment at most
`C d²` (`exact_power_i` with `draws_props`). -/
theorem power_i_of_column (T : Seminorm ℝ (ι → ℝ)) (C : ℝ)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hmeas : ∀ a, Measurable (fun ξ ↦ T (draw Z X a ξ)))
    (hmom : ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (T (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (C * (a ^ 2 / noiseDimension Z X)))
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < T (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T c) :
    (∀ b : Fin B, (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
        T (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) ≤ T (c + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (C * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal ((T (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T c) ^ 2)) ∧
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (T (c + σ⁻¹ • (noiseProjection Z X *ᵥ y))) (fun x ↦ T (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      B * (ENNReal.ofReal (C * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal ((T (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T c) ^ 2)) := by
  have ha : 0 ≤ (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) := div_nonneg (norm_nonneg _) hσ.le
  obtain ⟨hm, hM⟩ := draws_props T C Z X hmeas hmom (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ha B
  exact exact_power_i (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) T c
    (σ⁻¹ • (noiseProjection Z X *ᵥ y)) B (fun b ξs ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)) hm _ hM hΔ

/-- **Theorem `thm:exact-power` (i), whole-line KS statistic, actual rotations**,
`C_T = 2` (`power_i_of_column` with `Actual.ks_column`). -/
theorem power_i_ks (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < (ksSeminorm σw hσb u) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (ksSeminorm σw hσb u) c) :
    (∀ b : Fin B, (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
        (ksSeminorm σw hσb u) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) ≤ (ksSeminorm σw hσb u) (c + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (2 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal (((ksSeminorm σw hσb u) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (ksSeminorm σw hσb u) c) ^ 2)) ∧
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B ((ksSeminorm σw hσb u) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y))) (fun x ↦ (ksSeminorm σw hσb u) (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      B * (ENNReal.ofReal (2 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal (((ksSeminorm σw hσb u) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (ksSeminorm σw hσb u) c) ^ 2)) :=
  power_i_of_column _ 2 Z X (Actual.ks_column Z X hr σw hσb hanti hleft u).1 (Actual.ks_column Z X hr σw hσb hanti hleft u).2 y σ hσ c B hΔ

/-- **Theorem `thm:exact-power` (i), KS statistic on a finite grid (`K_n`), actual rotations**,
`C_T = 2` (`power_i_of_column` with `RateColumns.grid_column`). -/
theorem power_i_grid {K : Type} [Fintype K] [Nonempty K] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ) (t : K → ℝ)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < (finiteSeminorm (fun k ↦ weightVec σw u (t k))) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (finiteSeminorm (fun k ↦ weightVec σw u (t k))) c) :
    (∀ b : Fin B, (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
        (finiteSeminorm (fun k ↦ weightVec σw u (t k))) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) ≤ (finiteSeminorm (fun k ↦ weightVec σw u (t k))) (c + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (2 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal (((finiteSeminorm (fun k ↦ weightVec σw u (t k))) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (finiteSeminorm (fun k ↦ weightVec σw u (t k))) c) ^ 2)) ∧
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B ((finiteSeminorm (fun k ↦ weightVec σw u (t k))) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y))) (fun x ↦ (finiteSeminorm (fun k ↦ weightVec σw u (t k))) (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      B * (ENNReal.ofReal (2 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal (((finiteSeminorm (fun k ↦ weightVec σw u (t k))) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (finiteSeminorm (fun k ↦ weightVec σw u (t k))) c) ^ 2)) :=
  power_i_of_column _ 2 Z X (RateColumns.grid_column Z X hr σw hσb hanti hleft u t).1 (RateColumns.grid_column Z X hr σw hσb hanti hleft u t).2 y σ hσ c B hΔ

/-- **Theorem `thm:exact-power` (i), root-mean-square statistic, actual rotations**,
`C_T = 1` (`power_i_of_column` with `RateColumns.rms_column`). -/
theorem power_i_rms (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ → ι → ℝ) (hsm : Measurable s)
    (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < (rmsSeminorm μ s hsm hs) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (rmsSeminorm μ s hsm hs) c) :
    (∀ b : Fin B, (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
        (rmsSeminorm μ s hsm hs) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) ≤ (rmsSeminorm μ s hsm hs) (c + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (1 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal (((rmsSeminorm μ s hsm hs) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (rmsSeminorm μ s hsm hs) c) ^ 2)) ∧
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B ((rmsSeminorm μ s hsm hs) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y))) (fun x ↦ (rmsSeminorm μ s hsm hs) (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      B * (ENNReal.ofReal (1 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal (((rmsSeminorm μ s hsm hs) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - (rmsSeminorm μ s hsm hs) c) ^ 2)) :=
  power_i_of_column _ 1 Z X (RateColumns.rms_column Z X hr μ s hsm hs).1 (RateColumns.rms_column Z X hr μ s hsm hs).2 y σ hσ c B hΔ

/-- **Theorem `thm:exact-power` (iii) in the form of (i), actual rotations**:
for the minimum-`p` rule over the columns `j ∈ J` (each with its own
seminorm statistic and offset, all using the same draws),
`P{p̂_min > J/(B+1)} ≤ B C d²/Δ²` for any column `j₀` whose statistic has
second moment at most `C d²` (`exact_power_iii` with `reach_union_le` and
`draws_props`). -/
theorem power_iii_of_column {J : Type*} [Fintype J] [Nonempty J]
    (T : J → Seminorm ℝ (ι → ℝ)) (c : J → ι → ℝ) (j₀ : J) (C : ℝ)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hmeas : ∀ a, Measurable (fun ξ ↦ T j₀ (draw Z X a ξ)))
    (hmom : ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (T j₀ (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (C * (a ^ 2 / noiseDimension Z X)))
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (B : ℕ)
    (hΔ : 0 < T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
      (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
        (fun j ↦ T j (c j + σ⁻¹ • (noiseProjection Z X *ᵥ y)),
          fun b j ↦ T j (c j + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)))} ≤
      B * (ENNReal.ofReal (C * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal ((T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) ^ 2)) := by
  have ha : 0 ≤ (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) := div_nonneg (norm_nonneg _) hσ.le
  obtain ⟨hm, hM⟩ := draws_props (T j₀) C Z X hmeas hmom (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ha B
  refine (exact_power_iii (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) B
    (fun _ j ↦ T j (c j + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
    (fun ξs b j ↦ T j (c j + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))) j₀).trans ?_
  exact reach_union_le (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) (T j₀) (c j₀)
    (σ⁻¹ • (noiseProjection Z X *ᵥ y)) B (fun b ξs ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)) hm _ hM hΔ

/-- **Theorem `thm:exact-power` (iii) in the form of (i), detecting column a
whole-line KS statistic, actual rotations**, `C_T = 2` (`power_iii_of_column` with
`Actual.ks_column`). -/
theorem power_iii_ks {J : Type*} [Fintype J] [Nonempty J] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ)
    (T : J → Seminorm ℝ (ι → ℝ)) (c : J → ι → ℝ) (j₀ : J) (hT : T j₀ = ksSeminorm σw hσb u)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (B : ℕ)
    (hΔ : 0 < T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
      (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
        (fun j ↦ T j (c j + σ⁻¹ • (noiseProjection Z X *ᵥ y)),
          fun b j ↦ T j (c j + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)))} ≤
      B * (ENNReal.ofReal (2 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal ((T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) ^ 2)) :=
  power_iii_of_column T c j₀ 2 Z X (by rw [hT]; exact (Actual.ks_column Z X hr σw hσb hanti hleft u).1)
    (by rw [hT]; exact (Actual.ks_column Z X hr σw hσb hanti hleft u).2) y σ hσ B hΔ

/-- **Theorem `thm:exact-power` (iii) in the form of (i), detecting column a
KS statistic on a finite grid (`K_n`), actual rotations**, `C_T = 2` (`power_iii_of_column` with
`RateColumns.grid_column`). -/
theorem power_iii_grid {J : Type*} [Fintype J] [Nonempty J] {K : Type} [Fintype K] [Nonempty K] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ) (t : K → ℝ)
    (T : J → Seminorm ℝ (ι → ℝ)) (c : J → ι → ℝ) (j₀ : J) (hT : T j₀ = finiteSeminorm (fun k ↦ weightVec σw u (t k)))
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (B : ℕ)
    (hΔ : 0 < T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
      (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
        (fun j ↦ T j (c j + σ⁻¹ • (noiseProjection Z X *ᵥ y)),
          fun b j ↦ T j (c j + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)))} ≤
      B * (ENNReal.ofReal (2 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal ((T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) ^ 2)) :=
  power_iii_of_column T c j₀ 2 Z X (by rw [hT]; exact (RateColumns.grid_column Z X hr σw hσb hanti hleft u t).1)
    (by rw [hT]; exact (RateColumns.grid_column Z X hr σw hσb hanti hleft u t).2) y σ hσ B hΔ

/-- **Theorem `thm:exact-power` (iii) in the form of (i), detecting column a
root-mean-square statistic, actual rotations**, `C_T = 1` (`power_iii_of_column` with
`RateColumns.rms_column`). -/
theorem power_iii_rms {J : Type*} [Fintype J] [Nonempty J] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ → ι → ℝ) (hsm : Measurable s)
    (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1)
    (T : J → Seminorm ℝ (ι → ℝ)) (c : J → ι → ℝ) (j₀ : J) (hT : T j₀ = rmsSeminorm μ s hsm hs)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (B : ℕ)
    (hΔ : 0 < T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
      (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
        (fun j ↦ T j (c j + σ⁻¹ • (noiseProjection Z X *ᵥ y)),
          fun b j ↦ T j (c j + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)))} ≤
      B * (ENNReal.ofReal (1 * ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 / noiseDimension Z X)) /
        ENNReal.ofReal ((T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) ^ 2)) :=
  power_iii_of_column T c j₀ 1 Z X (by rw [hT]; exact (RateColumns.rms_column Z X hr μ s hsm hs).1)
    (by rw [hT]; exact (RateColumns.rms_column Z X hr μ s hsm hs).2) y σ hσ B hΔ

end RatePower
end EP

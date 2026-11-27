import EPPower
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real

/-! **The form of conditional tightness** (supplement, paragraph after the
proof of Theorem `thm:power`).

A conditionally centred Gaussian score `T^#` with conditional variance
`V ∼ Exp(1)` has a tight variance, yet for `0 < ε < 1` and every finite `R`
the probability `P{P^#(|T^#| > R) > ε}` is positive (`exp_score_not_tight`):
the conditional tail `P(|N(0, v)| > R)` exceeds `ε` for all large `v`
(`gaussian_tail_gt`, from the bound `P(|N(0, v)| ≤ R) ≤ 2R/√(2πv)`,
`gaussian_Icc_le`), and `V` exceeds every level with positive probability. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace EP

/-- `P(−R ≤ N(0, v) ≤ R) ≤ 2R/√(2πv)` for `v > 0`. -/
theorem gaussian_Icc_le (v : ℝ≥0) (hv : v ≠ 0) (R : ℝ) :
    gaussianReal 0 v (Icc (-R) R) ≤ ENNReal.ofReal ((√(2 * π * v))⁻¹ * (2 * R)) := by
  rw [gaussianReal_apply 0 hv]
  calc ∫⁻ x in Icc (-R) R, gaussianPDF 0 v x
      ≤ ∫⁻ _x in Icc (-R) R, ENNReal.ofReal (√(2 * π * v))⁻¹ := by
        apply lintegral_mono
        intro x
        unfold gaussianPDF gaussianPDFReal
        apply ENNReal.ofReal_le_ofReal
        have h1 : rexp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ (x - 0) ^ 2 / (2 * (v : ℝ)) := by positivity
          rw [neg_div]
          linarith
        have h0 : 0 ≤ (√(2 * π * v))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
        calc (√(2 * π * v))⁻¹ * rexp (-(x - 0) ^ 2 / (2 * v)) ≤ (√(2 * π * v))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h1 h0
          _ = _ := mul_one _
    _ = ENNReal.ofReal (√(2 * π * v))⁻¹ * volume (Icc (-R) R) := by
        rw [setLIntegral_const]
    _ = ENNReal.ofReal ((√(2 * π * v))⁻¹ * (2 * R)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        congr 1
        ring

/-- For every `R` and `ε < 1`, `P(|N(0, v)| > R) > ε` for all large `v`. -/
theorem gaussian_tail_gt (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (R : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v : ℝ, c < v →
      ENNReal.ofReal ε < gaussianReal 0 v.toNNReal {x | R < |x|} := by
  set R' := max R 0
  set c : ℝ := ((2 * R') / (1 - ε)) ^ 2 / (2 * π)
  refine ⟨c, by positivity, fun v hv ↦ ?_⟩
  have hc0 : 0 ≤ c := by positivity
  have hvpos : 0 < v := lt_of_le_of_lt hc0 hv
  have hvnn : v.toNNReal ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact hvpos
  have hvcoe : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hvpos.le
  have : IsProbabilityMeasure (gaussianReal 0 v.toNNReal) := inferInstance
  -- the complement is contained in `[−R', R']`
  have hsub : {x : ℝ | R < |x|}ᶜ ⊆ Icc (-R') R' := by
    intro x hx
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx
    have := le_max_left R 0
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hsmall : (√(2 * π * v))⁻¹ * (2 * R') < 1 - ε := by
    have hs : 0 < √(2 * π * v) := Real.sqrt_pos.mpr (by positivity)
    rw [inv_mul_lt_iff₀ hs]
    have h2 : 2 * R' / (1 - ε) < √(2 * π * v) := by
      rw [Real.lt_sqrt (by have := le_max_right R 0; positivity)]
      have : c < v := hv
      simp only [c] at this
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    rw [div_lt_iff₀ (by linarith)] at h2
    linarith
  have hcompl : gaussianReal 0 v.toNNReal {x : ℝ | R < |x|}ᶜ ≤
      ENNReal.ofReal ((√(2 * π * v))⁻¹ * (2 * R')) := by
    refine (measure_mono hsub).trans ?_
    have := gaussian_Icc_le v.toNNReal hvnn R'
    rwa [hvcoe] at this
  have hmeas : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const measurable_abs
  have hlt : gaussianReal 0 v.toNNReal {x : ℝ | R < |x|}ᶜ < ENNReal.ofReal (1 - ε) :=
    lt_of_le_of_lt hcompl ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hsmall)
  by_contra h
  push Not at h
  have hsum := measure_add_measure_compl (μ := gaussianReal 0 v.toNNReal) hmeas
  have hlt2 := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) h hlt
  rw [hsum, ← ENNReal.ofReal_add hε0.le (by linarith), show ε + (1 - ε) = 1 by ring,
    ENNReal.ofReal_one, measure_univ] at hlt2
  exact lt_irrefl _ hlt2

/-- **The `O_p` form of conditional tightness cannot be strengthened** (the
example after the proof of Theorem `thm:power`): if the conditional law of a
score is `N(0, V)` with `V ∼ Exp(1)`, then for `0 < ε < 1` and every finite
`R`, `P{P^#(|T^#| > R) > ε} > 0`. -/
theorem exp_score_not_tight (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (R : ℝ) :
    0 < expMeasure 1 {v : ℝ | ENNReal.ofReal ε < gaussianReal 0 v.toNNReal {x | R < |x|}} := by
  obtain ⟨c, hc0, hc⟩ := gaussian_tail_gt ε hε0 hε1 R
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsub : Ioi c ⊆ {v : ℝ | ENNReal.ofReal ε < gaussianReal 0 v.toNNReal {x | R < |x|}} :=
    fun v hv ↦ hc v hv
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hcdf := cdf_expMeasure_eq one_pos c
  simp only [hc0, ↓reduceIte] at hcdf
  rw [cdf_eq_real] at hcdf
  have hIoi : expMeasure 1 (Ioi c) = 1 - expMeasure 1 (Iic c) := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
  rw [hIoi]
  have hlt : expMeasure 1 (Iic c) < 1 := by
    have h1 : (expMeasure 1).real (Iic c) < 1 := by
      rw [hcdf]
      have := Real.exp_pos (-(1 * c))
      linarith
    rw [Measure.real] at h1
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp
      (by simpa using h1)
  exact tsub_pos_of_lt hlt

end EP

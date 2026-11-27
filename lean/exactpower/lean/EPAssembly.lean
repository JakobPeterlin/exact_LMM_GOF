import EPPower
import EPSupTransfer

/-! **Main-text Theorem `thm:consistency-main`, end to end**: the power bound
`P{p̂ > 1/(B+1) | y} ≤ B C_T/(r τ²)` for the root-mean-square statistic
(`power_bound_rms`, `C_CvM = 1`, any probability measure on the thresholds)
and for the supremum statistic over a finite threshold set
(`power_bound_sup`, `C_KS = 1 + 8/π`), for the actual exact secondary draws
`z_b = ‖z₀‖ Rξ_b/‖Rξ_b‖` with independent standard Gaussian `ξ_b`, any
offset `c` (zero for an `O`-type process), any response `y` and any
`σ̂ > 0` with `σ̂² ≥ ‖R y‖²/n` (ML and REML: `profiled_variance_ge`); the
supremum case uses the two cited theorems of module `EPSup`.  They compose
`exact_power_ii` (module `EPPower`) with `rms_moment_le` (module `EPMoment`)
and `sup_moment_lintegral` (module `EPSupTransfer`).  `rms_moment_eq` gives
the exact second moment `d² ∫ n⁻¹ s_tᵀ R s_t dμ(t)` of a root-mean-square
statistic and `power_bound_rms_exact` part (i) with that value (the remark
after Theorem `thm:exact-power`). -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace EP

open ResidualProcesses Matrix GaussianSubspaces ProjectedLikelihood RandomLMMKernels

variable {ι κ p K : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [Fintype K] [Nonempty K]

/-- The supremum statistic `m ↦ max_k |n^{-1/2} s_kᵀ m|` of the path of a
mark vector `m`, as a seminorm on mark vectors. -/
noncomputable def supSeminorm (s : K → ι → ℝ) : Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun m ↦ univ.sup' univ_nonempty
      (fun k ↦ |(Real.sqrt (Fintype.card ι))⁻¹ * (s k ⬝ᵥ m)|))
    (by
      intro x y
      apply Finset.sup'_le
      intro k _
      have h1 := Finset.le_sup' (fun k ↦ |(Real.sqrt (Fintype.card ι))⁻¹ * (s k ⬝ᵥ x)|)
        (Finset.mem_univ k)
      have h2 := Finset.le_sup' (fun k ↦ |(Real.sqrt (Fintype.card ι))⁻¹ * (s k ⬝ᵥ y)|)
        (Finset.mem_univ k)
      rw [dotProduct_add, mul_add]
      exact (abs_add_le _ _).trans (add_le_add h1 h2))
    (by
      intro a x
      rw [Real.norm_eq_abs, ← sup'_const_mul _ (abs_nonneg a)]
      congr 1
      funext k
      rw [dotProduct_smul, smul_eq_mul, ← abs_mul]
      ring_nf)

omit [DecidableEq ι] in
theorem supSeminorm_apply (s : K → ι → ℝ) (m : ι → ℝ) :
    supSeminorm s m = univ.sup' univ_nonempty
      (fun k ↦ |(Real.sqrt (Fintype.card ι))⁻¹ * (s k ⬝ᵥ m)|) := rfl

theorem supSeminorm_draw_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (s : K → ι → ℝ)
    (a : ℝ) : Measurable (fun ξ : ι → ℝ ↦ supSeminorm s
      ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ))) := by
  have : (fun ξ : ι → ℝ ↦ supSeminorm s
      ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ))) =
      univ.sup' univ_nonempty (fun k ξ ↦ |(Real.sqrt (Fintype.card ι))⁻¹ *
        (s k ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
          (noiseProjection Z X *ᵥ ξ)))|) := by
    funext ξ
    rw [supSeminorm_apply, Finset.sup'_apply]
  rw [this]
  apply Finset.measurable_sup'
  intro k _
  simp only [dotProduct]
  fun_prop

/-- **Theorem `thm:consistency-main`, supremum statistic.** -/
theorem power_bound_sup [Nonempty ι] [LinearOrder K] (hSF : SudakovFerniqueBM ι K)
    (hP : GaussianPoincare ι) (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (s : K → ι → ℝ) (hs : ∀ k i, 0 ≤ s k i ∧ s k i ≤ 1)
    (hmono : ∀ i, Monotone (fun k ↦ s k i)) (k₀ : K) (h0 : s k₀ = 0)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hσy : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2)
    (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < supSeminorm s (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - supSeminorm s c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (supSeminorm s (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ supSeminorm s (c + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) /
          ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξs b)‖) • (noiseProjection Z X *ᵥ ξs b))} ≤
      ENNReal.ofReal (B * (1 + 8 / Real.pi) / (noiseDimension Z X *
        ((supSeminorm s (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - supSeminorm s c) /
          Real.sqrt (Fintype.card ι)) ^ 2)) := by
  set a := ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ with ha_def
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hσ.le
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hr' : (0:ℝ) < noiseDimension Z X := by exact_mod_cast hr
  set Pm := Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)
  set z : Fin B → (Fin B → ι → ℝ) → ι → ℝ := fun b ξs ↦
    (a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξs b)‖) • (noiseProjection Z X *ᵥ ξs b)
  have hmeas := supSeminorm_draw_measurable Z X s a
  have hm : ∀ b, AEMeasurable (fun ξs ↦ supSeminorm s (z b ξs)) Pm := fun b ↦
    (hmeas.comp (measurable_pi_apply b)).aemeasurable
  have hd : a ^ 2 / (noiseDimension Z X : ℝ) ≤ Fintype.card ι / (noiseDimension Z X : ℝ) := by
    have h := radius_sq_le (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2) (σ ^ 2)
      (noiseDimension Z X) (Fintype.card ι) (by positivity) hr' hn hσy
    calc a ^ 2 / (noiseDimension Z X : ℝ)
        = ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / (σ ^ 2 * noiseDimension Z X) := by
          rw [ha_def, div_pow, div_div]
      _ ≤ _ := h
  have hM : ∀ b, ∫⁻ ξs, ENNReal.ofReal (supSeminorm s (z b ξs) ^ 2) ∂Pm ≤
      ENNReal.ofReal ((1 + 8 / Real.pi) * (a ^ 2 / noiseDimension Z X)) := by
    intro b
    have hmp := measurePreserving_eval (fun _ : Fin B ↦ standardNormalLaw ι) b
    have hf : Measurable (fun ξ : ι → ℝ ↦ ENNReal.ofReal (supSeminorm s
        ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hmeas.pow_const 2)
    refine le_of_eq_of_le (hmp.lintegral_comp hf) ?_
    exact sup_moment_lintegral hSF hP Z X hr s hs hmono k₀ h0 a ha
  have hC : (0:ℝ) ≤ 1 + 8 / Real.pi := by positivity
  have h := exact_power_ii Pm (supSeminorm s) c (σ⁻¹ • (noiseProjection Z X *ᵥ y)) B z hm
    (1 + 8 / Real.pi) (a ^ 2 / noiseDimension Z X) (noiseDimension Z X) (Fintype.card ι)
    hC hr' hn hd hM hΔ
  convert h using 3

/-! ### The root-mean-square statistic -/

section RMS

/-- Minkowski's inequality in `L²(μ)` for square-integrable real functions,
from the Cauchy–Schwarz inequality (discriminant argument). -/
theorem sqrt_integral_add_le (μ : Measure ℝ) (f g : ℝ → ℝ)
    (hf : Integrable (fun t ↦ f t ^ 2) μ) (hg : Integrable (fun t ↦ g t ^ 2) μ)
    (hfg : Integrable (fun t ↦ f t * g t) μ) :
    Real.sqrt (∫ t, (f t + g t) ^ 2 ∂μ) ≤
      Real.sqrt (∫ t, f t ^ 2 ∂μ) + Real.sqrt (∫ t, g t ^ 2 ∂μ) := by
  set A := ∫ t, f t ^ 2 ∂μ
  set C := ∫ t, g t ^ 2 ∂μ
  set D := ∫ t, f t * g t ∂μ
  have hA : 0 ≤ A := integral_nonneg (fun t ↦ sq_nonneg _)
  have hC : 0 ≤ C := integral_nonneg (fun t ↦ sq_nonneg _)
  have hexp : ∀ x : ℝ, ∫ t, (f t + x * g t) ^ 2 ∂μ = A + 2 * x * D + x ^ 2 * C := by
    intro x
    have : (fun t ↦ (f t + x * g t) ^ 2) =
        fun t ↦ f t ^ 2 + ((2 * x) * (f t * g t) + x ^ 2 * g t ^ 2) := by
      funext t
      ring
    have h2 : Integrable (fun t ↦ 2 * x * (f t * g t) + x ^ 2 * g t ^ 2) μ :=
      (hfg.const_mul _).add (hg.const_mul _)
    rw [this, integral_add hf h2, integral_add (hfg.const_mul _) (hg.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  have hdisc : discrim C (2 * D) A ≤ 0 := by
    apply discrim_le_zero
    intro x
    have h : 0 ≤ ∫ t, (f t + x * g t) ^ 2 ∂μ := integral_nonneg (fun t ↦ sq_nonneg _)
    rw [hexp x] at h
    nlinarith
  rw [discrim] at hdisc
  have hD : D ≤ Real.sqrt A * Real.sqrt C := by
    have hDsq : D ^ 2 ≤ A * C := by nlinarith
    have h1 : |D| ≤ Real.sqrt (A * C) := Real.abs_le_sqrt hDsq
    rw [Real.sqrt_mul hA] at h1
    exact (le_abs_self D).trans h1
  have hsum := hexp 1
  simp only [one_mul, mul_one, one_pow] at hsum
  rw [hsum]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hsA := Real.sq_sqrt hA
  have hsC := Real.sq_sqrt hC
  nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg C]

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ → ι → ℝ)

/-- The root-mean-square integrand of a mark vector. -/
noncomputable def rmsSq (m : ι → ℝ) (t : ℝ) : ℝ := ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ m)) ^ 2

omit [DecidableEq ι] in
theorem rms_integrable (hsm : Measurable s) (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1)
    (m m' : ι → ℝ) :
    Integrable (fun t ↦ ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ m)) *
      ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ m'))) μ := by
  have hb : ∀ (v : ι → ℝ) t, |s t ⬝ᵥ v| ≤ ∑ i, |v i| := by
    intro v t
    simp only [dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
    rw [abs_mul]
    nlinarith [abs_nonneg (v i), hs t i, abs_of_nonneg (hs t i).1]
  refine Integrable.of_bound (C := ((Real.sqrt (Fintype.card ι))⁻¹ * ∑ i, |m i|) *
      ((Real.sqrt (Fintype.card ι))⁻¹ * ∑ i, |m' i|)) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    simp only [dotProduct]
    fun_prop
  · refine ae_of_all _ (fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have h1 := hb m t
    have h2 := hb m' t
    have h0 : 0 ≤ (Real.sqrt (Fintype.card ι))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) (mul_le_mul_of_nonneg_left h2 h0)
      (mul_nonneg h0 (abs_nonneg _)) (mul_nonneg h0 (Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)))

/-- The root-mean-square statistic `m ↦ (∫ w_m² dμ)^{1/2}` as a seminorm on
mark vectors (Minkowski). -/
noncomputable def rmsSeminorm (hsm : Measurable s) (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1) :
    Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun m ↦ Real.sqrt (∫ t, ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ m)) ^ 2 ∂μ))
    (by
      intro x y
      have hsq : ∀ v : ι → ℝ, Integrable
          (fun t ↦ ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ v)) ^ 2) μ := by
        intro v
        simpa only [sq] using rms_integrable μ s hsm hs v v
      have h := sqrt_integral_add_le μ (fun t ↦ (Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ x))
        (fun t ↦ (Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ y)) (hsq x) (hsq y)
        (rms_integrable μ s hsm hs x y)
      simpa only [dotProduct_add, mul_add] using h)
    (by
      intro a x
      have : (fun t ↦ ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ (a • x))) ^ 2) =
          fun t ↦ a ^ 2 * ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ x)) ^ 2 := by
        funext t
        rw [dotProduct_smul, smul_eq_mul]
        ring
      simp only [this, integral_const_mul]
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, Real.norm_eq_abs])

/-- **Theorem `thm:consistency-main`, root-mean-square statistic** (`C_CvM = 1`),
for any probability measure `μ` on the thresholds and measurable weights in
`[0,1]`; no cited theorem is needed. -/
theorem power_bound_rms (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) [Nonempty ι]
    (hr : 0 < noiseDimension Z X) (hsm : Measurable s) (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hσy : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2)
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
  set a := ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ with ha_def
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hr' : (0:ℝ) < noiseDimension Z X := by exact_mod_cast hr
  set T := rmsSeminorm μ s hsm hs
  set Pm := Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)
  set z : Fin B → (Fin B → ι → ℝ) → ι → ℝ := fun b ξs ↦
    (a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξs b)‖) • (noiseProjection Z X *ᵥ ξs b)
  have hTsq : ∀ m, T m ^ 2 = ∫ t, ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ m)) ^ 2 ∂μ := by
    intro m
    exact Real.sq_sqrt (integral_nonneg (fun t ↦ sq_nonneg _))
  have hmeasT : Measurable (fun ξ : ι → ℝ ↦ T
      ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ))) := by
    have hF : Measurable (Function.uncurry fun (ξ : ι → ℝ) (t : ℝ) ↦
        ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ ((a /
          ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2) := by
      simp only [Function.uncurry_def, dotProduct]
      fun_prop
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sqrt
  have hm : ∀ b, AEMeasurable (fun ξs ↦ T (z b ξs)) Pm := fun b ↦
    (hmeasT.comp (measurable_pi_apply b)).aemeasurable
  have hd : a ^ 2 / (noiseDimension Z X : ℝ) ≤ Fintype.card ι / (noiseDimension Z X : ℝ) := by
    have h := radius_sq_le (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2) (σ ^ 2)
      (noiseDimension Z X) (Fintype.card ι) (by positivity) hr' hn hσy
    calc a ^ 2 / (noiseDimension Z X : ℝ)
        = ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / (σ ^ 2 * noiseDimension Z X) := by
          rw [ha_def, div_pow, div_div]
      _ ≤ _ := h
  have hM : ∀ b, ∫⁻ ξs, ENNReal.ofReal (T (z b ξs) ^ 2) ∂Pm ≤
      ENNReal.ofReal (1 * (a ^ 2 / noiseDimension Z X)) := by
    intro b
    have hmp := measurePreserving_eval (fun _ : Fin B ↦ standardNormalLaw ι) b
    have hf : Measurable (fun ξ : ι → ℝ ↦ ENNReal.ofReal (T
        ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hmeasT.pow_const 2)
    refine le_of_eq_of_le (hmp.lintegral_comp hf) ?_
    simp only [hTsq, one_mul]
    exact rms_moment_le Z X hr a μ s hsm hs
  have h := exact_power_ii Pm T c (σ⁻¹ • (noiseProjection Z X *ᵥ y)) B z hm
    1 (a ^ 2 / noiseDimension Z X) (noiseDimension Z X) (Fintype.card ι)
    zero_le_one hr' hn hd hM hΔ
  convert h using 3

/-- **The exact second moment of a root-mean-square statistic** (the remark
after Theorem `thm:exact-power`): `E T(w_z)² = d² ∫ n⁻¹ s_tᵀ R s_t dμ(t)`,
`d² = a²/r`, which can be computed from the data. -/
theorem rms_moment_eq [Nonempty ι] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (a : ℝ) (ha : 0 ≤ a) (hsm : Measurable s)
    (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1) :
    ∫ ξ, rmsSeminorm μ s hsm hs ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
        (noiseProjection Z X *ᵥ ξ)) ^ 2 ∂(standardNormalLaw ι) =
      a ^ 2 / noiseDimension Z X *
        ∫ t, (s t ⬝ᵥ (noiseProjection Z X *ᵥ s t)) / Fintype.card ι ∂μ := by
  have hTsq : ∀ m, rmsSeminorm μ s hsm hs m ^ 2 =
      ∫ t, ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ m)) ^ 2 ∂μ := fun m ↦
    Real.sq_sqrt (integral_nonneg (fun t ↦ sq_nonneg _))
  simp_rw [hTsq]
  set f : (ι → ℝ) → ℝ → ℝ := fun ξ t ↦ ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ
    ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2
  have hfm : Measurable (Function.uncurry f) := by
    simp only [f, Function.uncurry_def, dotProduct]
    fun_prop
  have hint : Integrable (Function.uncurry f) ((standardNormalLaw ι).prod μ) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (a ^ 2) (ae_of_all _ (fun x ↦ ?_))
    have h := point_abs_le Z X (s x.2) (hs x.2) a ha x.1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [f, Function.uncurry_def]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  change ∫ ξ, ∫ t, f ξ t ∂μ ∂(standardNormalLaw ι) = _
  rw [integral_integral_swap hint, ← integral_const_mul]
  congr 1
  funext t
  exact secondary_point_moment Z X hr a (s t)

/-- **Theorem `thm:exact-power` (i) with the exact second moment** of a
root-mean-square statistic in place of `C_T d²` (the remark after the
theorem): `P(p̂ > 1/(B+1)) ≤ B M/Δ²` with `M = d² ∫ n⁻¹ s_tᵀ R s_t dμ(t)`. -/
theorem power_bound_rms_exact [Nonempty ι] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (hsm : Measurable s) (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < rmsSeminorm μ s hsm hs (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) -
      rmsSeminorm μ s hsm hs c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (rmsSeminorm μ s hsm hs (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ rmsSeminorm μ s hsm hs (c + x))
        (fun b ↦ ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) /
          ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξs b)‖) • (noiseProjection Z X *ᵥ ξs b))} ≤
      B * (ENNReal.ofReal ((‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) ^ 2 /
          noiseDimension Z X * ∫ t, (s t ⬝ᵥ (noiseProjection Z X *ᵥ s t)) / Fintype.card ι ∂μ) /
        ENNReal.ofReal ((rmsSeminorm μ s hsm hs (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) -
          rmsSeminorm μ s hsm hs c) ^ 2)) := by
  set a := ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ with ha_def
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hσ.le
  set T := rmsSeminorm μ s hsm hs
  set Pm := Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)
  set z : Fin B → (Fin B → ι → ℝ) → ι → ℝ := fun b ξs ↦
    (a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξs b)‖) • (noiseProjection Z X *ᵥ ξs b)
  have hmeasT : Measurable (fun ξ : ι → ℝ ↦ T
      ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ))) := by
    have hF : Measurable (Function.uncurry fun (ξ : ι → ℝ) (t : ℝ) ↦
        ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ ((a /
          ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2) := by
      simp only [Function.uncurry_def, dotProduct]
      fun_prop
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sqrt
  have hm : ∀ b, AEMeasurable (fun ξs ↦ T (z b ξs)) Pm := fun b ↦
    (hmeasT.comp (measurable_pi_apply b)).aemeasurable
  have hbd : ∀ ξ : ι → ℝ, T ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
      (noiseProjection Z X *ᵥ ξ)) ^ 2 ≤ a ^ 2 := by
    intro ξ
    have hTsq : T ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
        (noiseProjection Z X *ᵥ ξ)) ^ 2 = ∫ t, ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ
          ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg (fun t ↦ sq_nonneg _))
    rw [hTsq]
    calc _ ≤ ∫ _t, a ^ 2 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ (fun t ↦ sq_nonneg _))
            (integrable_const _) (ae_of_all _ (fun t ↦ ?_))
          beta_reduce
          exact (sq_abs _).symm.trans_le
            (pow_le_pow_left₀ (abs_nonneg _) (point_abs_le Z X (s t) (hs t) a ha ξ) 2)
      _ = a ^ 2 := by simp
  have hM : ∀ b, ∫⁻ ξs, ENNReal.ofReal (T (z b ξs) ^ 2) ∂Pm ≤
      ENNReal.ofReal (a ^ 2 / noiseDimension Z X *
        ∫ t, (s t ⬝ᵥ (noiseProjection Z X *ᵥ s t)) / Fintype.card ι ∂μ) := by
    intro b
    have hmp := measurePreserving_eval (fun _ : Fin B ↦ standardNormalLaw ι) b
    have hf : Measurable (fun ξ : ι → ℝ ↦ ENNReal.ofReal (T
        ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hmeasT.pow_const 2)
    refine le_of_eq_of_le (hmp.lintegral_comp hf) (le_of_eq ?_)
    have hint : Integrable (fun ξ : ι → ℝ ↦ T ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
        (noiseProjection Z X *ᵥ ξ)) ^ 2) (standardNormalLaw ι) :=
      Integrable.of_bound (hmeasT.pow_const 2).aestronglyMeasurable (a ^ 2)
        (ae_of_all _ (fun ξ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd ξ))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun ξ ↦ sq_nonneg _)),
      rms_moment_eq μ s Z X hr a ha hsm hs]
  exact (exact_power_i Pm T c (σ⁻¹ • (noiseProjection Z X *ᵥ y)) B z hm _ hM hΔ).2

end RMS

end EP

import EPPower
import ResidualProcesses.FittedGridConsistency

/-! **Root-CvM variant of Theorem `thm:power`** (supplement, paragraph
"Root-CvM statistics" of Section "Root-CvM statistics and consistency of the
exact tests").

The root statistic of a bounded path `W` is `‖W‖_{L²(μ)}`, here
`eLpNorm W 2 μ` (in `ℝ≥0∞`; it is `∞` for a nonmeasurable path), for a
probability measure `μ` on the thresholds that may depend on the data.

* `rootCvm_le_ks`: `‖W‖_{L²(μ)} ≤ sup_t |W(t)|` for a measurable path;
* `rootCvm_primary_diverges`: under `P{‖m‖_{L²(μ)} ≥ √c} → 1`,
  `sup_t |n^{-1/2} W*(t) − m(t)| → 0` and (P3), the primary root statistic
  exceeds `(√c − η)√n` with probability tending to one, for every `η > 0`
  (Minkowski's inequality in `L²(μ)`);
* `pvalue_of_diverge`: a diverging primary statistic and a conditionally
  tight secondary statistic (`O_p` form) give a conditional `p`-value
  tending to zero in probability;
* `rootCvm_consistency`: the root-CvM test with the working-Gaussian
  secondary paths is consistent, its conditional tightness transferred from
  the KS statistic;
* `rootCvm_mc_rejects`: the Monte Carlo version with fixed `B`: at any level
  `α` with `α(B+1) ≥ 1` the conditional probability of `{p̂ > α}` tends to
  zero in probability (so `P(p̂ ≤ α) → 1`), through
  `Consistency.mc_pvalue_rejects`;
* `exact_consistency_rootCvm`: Corollary `cor:exact-consistency` (b), the
  exact root-CvM test of an `O`-type process, through `consistency_of_bound`
  with any `δ < √c`. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace EP

open ResidualProcesses BoundedProcesses

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I] {Ξ : ℕ → Type*}
  [∀ m, MeasurableSpace (Ξ m)]

/-- The root-CvM statistic of a measurable path is at most its KS statistic. -/
theorem rootCvm_le_ks (μ : Measure I) [IsProbabilityMeasure μ] (f : BoundedPath I)
    (hf : AEStronglyMeasurable (fun t ↦ f t) μ) :
    eLpNorm (fun t ↦ f t) 2 μ ≤ ENNReal.ofReal ‖f‖ := by
  have hb : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖f‖ := ae_of_all _ (fun t ↦ by
    rw [Real.norm_eq_abs]
    exact Consistency.abs_apply_le_norm f t)
  refine (eLpNorm_le_of_ae_bound (C := ‖f‖) hf hb).trans_eq ?_
  simp

/-- Sup-norm control in `L²(μ)`. -/
theorem rootCvm_sub_le (μ : Measure I) [IsProbabilityMeasure μ] (f g : BoundedPath I)
    (hf : AEStronglyMeasurable (fun t ↦ f t) μ) (hg : AEStronglyMeasurable (fun t ↦ g t) μ) :
    eLpNorm (fun t ↦ g t) 2 μ ≤ eLpNorm (fun t ↦ f t) 2 μ + ENNReal.ofReal ‖g - f‖ := by
  have hsplit : (fun t ↦ g t) = (fun t ↦ f t) + (fun t ↦ (g - f) t) := by
    funext t
    simp
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl ?_)
  have hm : AEStronglyMeasurable (fun t ↦ (g - f) t) μ := by
    have : (fun t ↦ (g - f) t) = (fun t ↦ g t) - (fun t ↦ f t) := by
      funext t
      simp
    rw [this]
    exact hg.sub hf
  exact rootCvm_le_ks μ (g - f) hm

/-- **The primary root-CvM statistic diverges.** -/
theorem rootCvm_primary_diverges (P : Measure Ω) (N : ℕ → ℕ) (hN : ∀ m, 0 < N m)
    (μ : ℕ → Ω → Measure I) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (What Wstar mfun : ℕ → Ω → BoundedPath I)
    (hWm : ∀ m ω, AEStronglyMeasurable (fun t ↦ What m ω t) (μ m ω))
    (hmm : ∀ m ω, AEStronglyMeasurable (fun t ↦ mfun m ω t) (μ m ω))
    (c : ℝ)
    (hP1 : Tendsto (fun m ↦ P {ω | eLpNorm (fun t ↦ mfun m ω t) 2 (μ m ω) <
      ENNReal.ofReal (Real.sqrt c)}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖(Real.sqrt (N m))⁻¹ • Wstar m ω - mfun m ω‖}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω - Wstar m ω‖ / Real.sqrt (N m)}) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun m ↦ P {ω | eLpNorm (fun t ↦ What m ω t) 2 (μ m ω) <
      ENNReal.ofReal ((Real.sqrt c - η) * Real.sqrt (N m))}) atTop (𝓝 0) := by
  apply Consistency.tendsto_zero_of_subset_union₃ P _ _ _ _ _ hP1 (hP2 (η/2) (by positivity))
    (hP3 (η/2) (by positivity))
  intro m ω hω
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
  change eLpNorm (fun t ↦ What m ω t) 2 (μ m ω) <
    ENNReal.ofReal ((Real.sqrt c - η) * Real.sqrt (N m)) at hω
  set s := Real.sqrt (N m) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hN m)
  set g : BoundedPath I := s • mfun m ω
  -- `‖Ŵ − √n m‖ ≤ √n η`
  have hgap : ‖g - What m ω‖ ≤ s * η := by
    have e1 : g - What m ω = (Wstar m ω - What m ω) - s • (s⁻¹ • Wstar m ω - mfun m ω) := by
      simp only [g, smul_sub, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
      abel
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos, norm_sub_rev]
    have h3' : ‖What m ω - Wstar m ω‖ ≤ s * (η / 2) := by
      rw [div_le_iff₀ hspos] at h3
      linarith
    nlinarith
  have hgm : AEStronglyMeasurable (fun t ↦ g t) (μ m ω) := by
    have : (fun t ↦ g t) = fun t ↦ s * mfun m ω t := by
      funext t
      simp [g]
    rw [this]
    exact (hmm m ω).const_mul s
  have htri := rootCvm_sub_le (μ m ω) (What m ω) g (hWm m ω) hgm
  have hgnorm : eLpNorm (fun t ↦ g t) 2 (μ m ω) =
      ENNReal.ofReal s * eLpNorm (fun t ↦ mfun m ω t) 2 (μ m ω) := by
    have : (fun t ↦ g t) = s • (fun t ↦ mfun m ω t) := by
      funext t
      simp [g]
    rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal hspos.le]
  have hlow : ENNReal.ofReal (s * Real.sqrt c) ≤ eLpNorm (fun t ↦ g t) 2 (μ m ω) := by
    rw [hgnorm, ENNReal.ofReal_mul hspos.le]
    gcongr
  have hup : eLpNorm (fun t ↦ g t) 2 (μ m ω) ≤
      eLpNorm (fun t ↦ What m ω t) 2 (μ m ω) + ENNReal.ofReal (s * η) :=
    htri.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hgap))
  have hfin : ENNReal.ofReal ((Real.sqrt c - η) * s) ≤ eLpNorm (fun t ↦ What m ω t) 2 (μ m ω) := by
    have hle := hlow.trans hup
    calc ENNReal.ofReal ((Real.sqrt c - η) * s) = ENNReal.ofReal (s * Real.sqrt c - s * η) := by
          ring_nf
      _ = ENNReal.ofReal (s * Real.sqrt c) - ENNReal.ofReal (s * η) :=
          ENNReal.ofReal_sub _ (by positivity)
      _ ≤ _ := tsub_le_iff_right.mpr hle
  exact absurd hω (not_lt.mpr hfin)

/-- **The conditional `p`-value tends to zero** when the primary statistic
exceeds `L_m → ∞` with probability tending to one and the secondary statistic
is conditionally tight in the `O_p` form. -/
theorem pvalue_of_diverge (P : Measure Ω) (ν : (m : ℕ) → Measure (Ξ m))
    (T0 : ℕ → Ω → ℝ≥0∞) (Tsec : (m : ℕ) → Ω → Ξ m → ℝ≥0∞) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hprim : Tendsto (fun m ↦ P {ω | T0 m ω < ENNReal.ofReal (L m)}) atTop (𝓝 0))
    (htight : ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | ENNReal.ofReal R < Tsec m ω ξ}} < ENNReal.ofReal η')
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < ν m {ξ | T0 m ω ≤ Tsec m ω ξ}}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, hr0, hrpos, hrδ⟩ : ∃ r : ℝ, 0 ≤ r ∧ 0 < ENNReal.ofReal r ∧ ENNReal.ofReal r < δ := by
    obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    exact ⟨r, hr0, hr1, hr2⟩
  have hrpos' : 0 < r := ENNReal.ofReal_pos.mp hrpos
  obtain ⟨R, hR⟩ := htight ε (r / 2) hε (by positivity)
  have hP := hprim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < r / 2)))
  have hLev := hL.eventually_gt_atTop (max R 0)
  filter_upwards [hR, hP, hLev] with m hm1 hm2 hm3
  have hsub : {ω | ENNReal.ofReal ε < ν m {ξ | T0 m ω ≤ Tsec m ω ξ}} ⊆
      {ω | T0 m ω < ENNReal.ofReal (L m)} ∪
        {ω | ENNReal.ofReal ε < ν m {ξ | ENNReal.ofReal R < Tsec m ω ξ}} := by
    intro ω hω
    by_cases h : T0 m ω < ENNReal.ofReal (L m)
    · exact Or.inl h
    · right
      refine lt_of_lt_of_le hω (measure_mono ?_)
      intro ξ hξ
      have hLpos : 0 < L m := lt_of_le_of_lt (le_max_right _ _) hm3
      have hRL : ENNReal.ofReal R < ENNReal.ofReal (L m) :=
        (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr (lt_of_le_of_lt (le_max_left _ _) hm3)
      exact lt_of_lt_of_le hRL ((not_lt.mp h).trans hξ)
  calc P {ω | ENNReal.ofReal ε < ν m {ξ | T0 m ω ≤ Tsec m ω ξ}}
      ≤ P {ω | T0 m ω < ENNReal.ofReal (L m)} +
          P {ω | ENNReal.ofReal ε < ν m {ξ | ENNReal.ofReal R < Tsec m ω ξ}} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add hm2.le hm1.le
    _ = ENNReal.ofReal r := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    _ ≤ δ := hrδ.le

/-- **Root-CvM variant of Theorem `thm:power`.**  Under the two root-CvM
conditions and (P3) for the primary process, and conditional tightness of the
KS statistic of measurable secondary paths (the conclusion of
`Consistency.secondary_statistic_tight` under (S0), (S1), (P0)), the
conditional `p`-value of the root-CvM test tends to zero in probability. -/
theorem rootCvm_consistency (P : Measure Ω) (ν : (m : ℕ) → Measure (Ξ m))
    (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (hNt : Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop)
    (μ : ℕ → Ω → Measure I) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (What Wstar mfun : ℕ → Ω → BoundedPath I) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (hWm : ∀ m ω, AEStronglyMeasurable (fun t ↦ What m ω t) (μ m ω))
    (hmm : ∀ m ω, AEStronglyMeasurable (fun t ↦ mfun m ω t) (μ m ω))
    (hsm : ∀ m ω ξ, AEStronglyMeasurable (fun t ↦ Wsec m ω ξ t) (μ m ω))
    (c : ℝ) (hc : 0 < c)
    (hP1 : Tendsto (fun m ↦ P {ω | eLpNorm (fun t ↦ mfun m ω t) 2 (μ m ω) <
      ENNReal.ofReal (Real.sqrt c)}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖(Real.sqrt (N m))⁻¹ • Wstar m ω - mfun m ω‖}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω - Wstar m ω‖ / Real.sqrt (N m)}) atTop (𝓝 0))
    (htight : ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}} < ENNReal.ofReal η')
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < ν m {ξ |
      eLpNorm (fun t ↦ What m ω t) 2 (μ m ω) ≤ eLpNorm (fun t ↦ Wsec m ω ξ t) 2 (μ m ω)}})
      atTop (𝓝 0) := by
  have hc' : 0 < Real.sqrt c / 2 := by positivity
  have hprim := rootCvm_primary_diverges P N hN μ What Wstar mfun hWm hmm c hP1 hP2 hP3
    (Real.sqrt c / 2) hc'
  refine pvalue_of_diverge P ν _ _ (fun m ↦ (Real.sqrt c - Real.sqrt c / 2) * Real.sqrt (N m))
    ?_ hprim ?_ ε hε
  · have : Real.sqrt c - Real.sqrt c / 2 = Real.sqrt c / 2 := by ring
    rw [this]
    exact hNt.const_mul_atTop hc'
  · intro η η' hη hη'
    obtain ⟨R, hR⟩ := htight η η' hη hη'
    refine ⟨R, hR.mono (fun m hm ↦ lt_of_le_of_lt (measure_mono ?_) hm)⟩
    intro ω hω
    refine lt_of_lt_of_le hω (measure_mono ?_)
    intro ξ hξ
    have h1 := rootCvm_le_ks (μ m ω) (Wsec m ω ξ) (hsm m ω ξ)
    have h2 : ENNReal.ofReal R < ENNReal.ofReal ‖Wsec m ω ξ‖ := lt_of_lt_of_le hξ h1
    exact ((ENNReal.ofReal_lt_ofReal_iff'.mp h2).1)

/-- **Root-CvM variant of Theorem `thm:power`, Monte Carlo `p`-value with
fixed `B`.**  Under the hypotheses of `rootCvm_consistency`, for every `B` and
every level `α` with `α(B+1) ≥ 1`, the conditional probability (over `B`
independent secondary draws) that the Monte Carlo `p`-value of the root-CvM
test exceeds `α` tends to zero in probability; hence `P(p̂ ≤ α) → 1`. -/
theorem rootCvm_mc_rejects (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (hNt : Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop)
    (μ : ℕ → Ω → Measure I) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (What Wstar mfun : ℕ → Ω → BoundedPath I) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (hWm : ∀ m ω, AEStronglyMeasurable (fun t ↦ What m ω t) (μ m ω))
    (hmm : ∀ m ω, AEStronglyMeasurable (fun t ↦ mfun m ω t) (μ m ω))
    (hsm : ∀ m ω ξ, AEStronglyMeasurable (fun t ↦ Wsec m ω ξ t) (μ m ω))
    (c : ℝ) (hc : 0 < c)
    (hP1 : Tendsto (fun m ↦ P {ω | eLpNorm (fun t ↦ mfun m ω t) 2 (μ m ω) <
      ENNReal.ofReal (Real.sqrt c)}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖(Real.sqrt (N m))⁻¹ • Wstar m ω - mfun m ω‖}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω - Wstar m ω‖ / Real.sqrt (N m)}) atTop (𝓝 0))
    (htight : ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}} < ENNReal.ofReal η')
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α * ((B:ℝ) + 1)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      Measure.pi (fun _ : Fin B ↦ ν m) {ξs | α <
        Consistency.mcPValue B (eLpNorm (fun t ↦ What m ω t) 2 (μ m ω)).toReal
          (fun ξ ↦ (eLpNorm (fun t ↦ Wsec m ω ξ t) 2 (μ m ω)).toReal) ξs}}) atTop (𝓝 0) := by
  have hp := rootCvm_consistency P ν N hN hNt μ What Wstar mfun Wsec hWm hmm hsm c hc
    hP1 hP2 hP3 htight
  have hp' : ∀ ε' : ℝ, 0 < ε' → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε' < ν m {ξ |
      ‖FittedGridConsistency.statisticPath (eLpNorm (fun t ↦ What m ω t) 2 (μ m ω)).toReal‖ ≤
        ‖FittedGridConsistency.statisticPath
          (eLpNorm (fun t ↦ Wsec m ω ξ t) 2 (μ m ω)).toReal‖}}) atTop (𝓝 0) := by
    intro ε' hε'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hp ε' hε')
      (fun _ ↦ bot_le) (fun m ↦ measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine lt_of_lt_of_le hω (measure_mono ?_)
    intro ξ hξ
    simp only [Set.mem_ofPred_eq, FittedGridConsistency.statisticPath_norm,
      abs_of_nonneg ENNReal.toReal_nonneg] at hξ ⊢
    have h0 : eLpNorm (fun t ↦ What m ω t) 2 (μ m ω) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rootCvm_le_ks (μ m ω) (What m ω) (hWm m ω))
    have h1 : eLpNorm (fun t ↦ Wsec m ω ξ t) 2 (μ m ω) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rootCvm_le_ks (μ m ω) (Wsec m ω ξ) (hsm m ω ξ))
    exact (ENNReal.toReal_le_toReal h0 h1).mp hξ
  have h := Consistency.mc_pvalue_rejects P ν
    (fun m ω ↦ FittedGridConsistency.statisticPath (eLpNorm (fun t ↦ What m ω t) 2 (μ m ω)).toReal)
    (fun m ω ξ ↦ FittedGridConsistency.statisticPath
      (eLpNorm (fun t ↦ Wsec m ω ξ t) 2 (μ m ω)).toReal) hp' B α hα ε hε
  simpa only [FittedGridConsistency.statisticPath_norm, abs_of_nonneg ENNReal.toReal_nonneg]
    using h

/-- **Corollary `cor:exact-consistency` (b).**  For an `O`-type process (offset
zero) with `τ = ‖Ŵ‖_{L²(μ)}/√n`, under the two root-CvM conditions and (P3),
for any `0 < δ < √c`: if the conditional probability `prej` of
`{p̂ > 1/(B+1)}` is at most `K/(r τ²)` whenever `τ ≥ δ` (Theorem
`thm:exact-power` (ii) with `K = B C_T`, `C_T = 1`) and `r → ∞`, then
`prej → 0` in probability. -/
theorem exact_consistency_rootCvm (P : Measure Ω) (N : ℕ → ℕ) (hN : ∀ m, 0 < N m)
    (μ : ℕ → Ω → Measure I) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (What Wstar mfun : ℕ → Ω → BoundedPath I)
    (hWm : ∀ m ω, AEStronglyMeasurable (fun t ↦ What m ω t) (μ m ω))
    (hmm : ∀ m ω, AEStronglyMeasurable (fun t ↦ mfun m ω t) (μ m ω))
    (c : ℝ)
    (hP1 : Tendsto (fun m ↦ P {ω | eLpNorm (fun t ↦ mfun m ω t) 2 (μ m ω) <
      ENNReal.ofReal (Real.sqrt c)}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖(Real.sqrt (N m))⁻¹ • Wstar m ω - mfun m ω‖}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω - Wstar m ω‖ / Real.sqrt (N m)}) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) (hδc : δ < Real.sqrt c)
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (K : ℝ) (hK : 0 ≤ K) (prej : ℕ → Ω → ℝ≥0∞)
    (hbound : ∀ m ω, δ ≤ (eLpNorm (fun t ↦ What m ω t) 2 (μ m ω)).toReal / Real.sqrt (N m) →
      prej m ω ≤ ENNReal.ofReal (K / (r m *
        ((eLpNorm (fun t ↦ What m ω t) 2 (μ m ω)).toReal / Real.sqrt (N m)) ^ 2)))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < prej m ω}) atTop (𝓝 0) := by
  have hprim := rootCvm_primary_diverges P N hN μ What Wstar mfun hWm hmm c hP1 hP2 hP3
    (Real.sqrt c - δ) (by linarith)
  refine consistency_of_bound P r hr K δ hK hδ
    (fun m ω ↦ (eLpNorm (fun t ↦ What m ω t) 2 (μ m ω)).toReal / Real.sqrt (N m)) prej hbound
    ?_ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprim
    (fun _ ↦ bot_le) (fun m ↦ measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hs : 0 < Real.sqrt (N m) := Real.sqrt_pos.mpr (by exact_mod_cast hN m)
  have hfin : eLpNorm (fun t ↦ What m ω t) 2 (μ m ω) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rootCvm_le_ks (μ m ω) (What m ω) (hWm m ω))
  rw [div_lt_iff₀ hs] at hω
  rw [show (Real.sqrt c - (Real.sqrt c - δ)) * Real.sqrt (N m) = δ * Real.sqrt (N m) by ring,
    ← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hω

end EP

import EPRateColumns

/-! **Lemma `lem:exact-secondary-moment` with `C_T = 2` for every threshold
set, without cited theorems.**

The supremum case in module `EPKolmogorov` (`sup_moment_seq`) has the
constant `1 + 8/π` and the cited hypotheses `SudakovFerniqueFinite`,
`GaussianPoincare`.  Here the supremum over any set `𝒯` of thresholds (in
particular any countable set) of the path with weights `σ(û_i − t)` is
bounded by the whole-line supremum, so `OrderedKS.whole_line` (finite
Gaussian reflections, Abel summation, the radial identity) gives the printed
constant `C_KS = 2` by monotonicity:

* `sup_moment_set`, `sup_moment_set_lintegral`: `E T(w_z)² ≤ 2 d²`,
  `d² = a²/r`, for a nonincreasing, left-continuous weight with values in
  `[0,1]` (left continuity makes the whole-line supremum measurable);
* `exact_secondary_moment`: the whole lemma for such a weight: the first
  display (`secondary_point_moment`, `secondary_point_le`), the supremum
  case with `C_T = 2` and the root-mean-square case with `C_T = 1`
  (`RateColumns.rms_column`, from `rms_moment_le`);
* `exact_secondary_moment_indicator`, `exact_secondary_moment_smooth`: the
  same for the two weights of the paper, the indicator weight (`λ = ∞`) and
  every continuous weight (`SmoothWeights.Weight`, e.g. the quintic weight
  `QuinticSmoothing.weight λ`), with no hypothesis on the weight left.

None of these theorems, nor any theorem of `EPRateML`, `EPRateJoint`,
`EPRateColumns`, `EPRatePower`, takes `SudakovFerniqueFinite`,
`SudakovFerniqueBM` or `GaussianPoincare` as a hypothesis. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace EP
namespace RateMoment

open ResidualProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels

variable {ι κ p : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype p] [DecidableEq p]

omit [Nonempty ι] [DecidableEq ι] in
/-- The weight vectors `t ↦ (σ(u_i − t))_i` of a nonincreasing weight are
measurable in the threshold. -/
theorem weightVec_measurable (σw : ℝ → ℝ) (hanti : Antitone σw) (u : ι → ℝ) :
    Measurable (weightVec σw u) := by
  have hm : Measurable σw := hanti.measurable
  refine measurable_pi_iff.mpr (fun i ↦ ?_)
  change Measurable (fun t ↦ σw (u i - t))
  fun_prop

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem weightVec_bounds (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (u : ι → ℝ) :
    ∀ t i, 0 ≤ weightVec σw u t i ∧ weightVec σw u t i ≤ 1 :=
  fun _ _ ↦ hσb _

/-- The whole-line supremum of the secondary path, as a function of the
draw, is measurable, lies in `[0, a]`, and dominates the supremum over every
threshold set. -/
theorem whole_line_props (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    Measurable (fun ξ ↦ ⨆ t : ℝ, |pathVal (weightVec σw u t) (draw Z X a ξ)|) ∧
    (∀ ξ, 0 ≤ ⨆ t : ℝ, |pathVal (weightVec σw u t) (draw Z X a ξ)|) ∧
    (∀ ξ, ⨆ t : ℝ, |pathVal (weightVec σw u t) (draw Z X a ξ)| ≤ a) ∧
    ∀ (𝒯 : Set ℝ) ξ, ⨆ t : 𝒯, |pathVal (weightVec σw u t) (draw Z X a ξ)| ≤
      ⨆ t : ℝ, |pathVal (weightVec σw u t) (draw Z X a ξ)| := by
  have hf : ∀ ξ v, |pathVal (weightVec σw u v) (draw Z X a ξ)| ≤ a := fun ξ v ↦
    abs_pathVal_draw_le Z X (weightVec σw u v) (fun _ ↦ hσb _) a ha ξ
  have bdd : ∀ ξ, BddAbove (Set.range (fun v ↦ |pathVal (weightVec σw u v) (draw Z X a ξ)|)) :=
    fun ξ ↦ ⟨a, by rintro _ ⟨v, rfl⟩; exact hf ξ v⟩
  have hnn : ∀ ξ, 0 ≤ ⨆ t : ℝ, |pathVal (weightVec σw u t) (draw Z X a ξ)| :=
    fun ξ ↦ Real.iSup_nonneg (fun _ ↦ abs_nonneg _)
  refine ⟨?_, hnn, fun ξ ↦ ciSup_le (hf ξ), fun 𝒯 ξ ↦ ?_⟩
  · simp_rw [sup_real_eq_sup_seq σw hσb hleft u]
    exact Measurable.iSup (fun j ↦ draw_measurable Z X a _)
  · exact Real.iSup_le (fun t ↦ le_ciSup (bdd ξ) (t : ℝ)) (hnn ξ)

/-- **Supremum case of Lemma `lem:exact-secondary-moment` with `C_KS = 2`,
any threshold set** (`OrderedKS.whole_line` and monotonicity):
`E{sup_{t ∈ 𝒯} |w_z(t)|}² ≤ 2 d²`, `d² = a²/r`.  For a countable `𝒯` the
supremum is a measurable function of the draw (`sup_measurable_seq`). -/
theorem sup_moment_set (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ) (𝒯 : Set ℝ)
    (a : ℝ) (ha : 0 ≤ a) :
    ∫ ξ, (⨆ t : 𝒯, |pathVal (weightVec σw u t) (draw Z X a ξ)|) ^ 2 ∂(standardNormalLaw ι) ≤
      2 * (a ^ 2 / noiseDimension Z X) := by
  obtain ⟨meas, hnn, hle, hsub⟩ := whole_line_props Z X σw hσb hleft u a ha
  have hi : Integrable (fun ξ ↦ (⨆ t : ℝ, |pathVal (weightVec σw u t) (draw Z X a ξ)|) ^ 2)
      (standardNormalLaw ι) :=
    Integrable.of_bound (meas.pow_const 2).aestronglyMeasurable (a ^ 2) (ae_of_all _ (fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hnn ξ) (hle ξ) 2))
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ sq_nonneg _)) hi
    (ae_of_all _ (fun ξ ↦ ?_))).trans (OrderedKS.whole_line Z X hr σw hσb hanti u a ha)
  exact pow_le_pow_left₀ (Real.iSup_nonneg (fun _ ↦ abs_nonneg _)) (hsub 𝒯 ξ) 2

/-- The same in the `ℝ≥0∞` form of hypothesis `hM` of `exact_power_i`
(no measurability of the supremum over `𝒯` is needed). -/
theorem sup_moment_set_lintegral (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ) (𝒯 : Set ℝ)
    (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ ξ, ENNReal.ofReal ((⨆ t : 𝒯, |pathVal (weightVec σw u t) (draw Z X a ξ)|) ^ 2)
      ∂(standardNormalLaw ι) ≤ ENNReal.ofReal (2 * (a ^ 2 / noiseDimension Z X)) := by
  obtain ⟨meas, hnn, hle, hsub⟩ := whole_line_props Z X σw hσb hleft u a ha
  refine le_trans (lintegral_mono (fun ξ ↦ ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (Real.iSup_nonneg (fun _ ↦ abs_nonneg _)) (hsub 𝒯 ξ) 2))) ?_
  exact lintegral_sq_le _ _ meas a hnn hle _ (OrderedKS.whole_line Z X hr σw hσb hanti u a ha)

omit [Nonempty ι] in
/-- For a countable threshold set, enumerated by a sequence, the supremum is
a measurable function of the draw. -/
theorem sup_measurable_seq (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (σw : ℝ → ℝ) (u : ι → ℝ)
    (e : ℕ → ℝ) (a : ℝ) :
    Measurable (fun ξ ↦ ⨆ j, |pathVal (weightVec σw u (e j)) (draw Z X a ξ)|) :=
  Measurable.iSup (fun j ↦ draw_measurable Z X a _)

/-- **Lemma `lem:exact-secondary-moment`** for the weights `σ(û_i − t)` of a
nonincreasing, left-continuous weight with values in `[0,1]`, with
`z = a Rξ/‖Rξ‖` and `d² = a²/r`:
(1) `E w_z(t)² = d² n⁻¹ s_tᵀ R s_t ≤ d²` for every `t`;
(2) `E{sup_{t ∈ 𝒯} |w_z(t)|}² ≤ 2 d²` for every threshold set `𝒯`
(`C_KS = 2`), in both forms;
(3) `E T(w_z)² ≤ 1 · d²` for the root-mean-square statistic of any
probability measure `μ` (`C_CvM = 1`).
Combines `secondary_point_moment`, `secondary_point_le`, `sup_moment_set`,
`sup_moment_set_lintegral` and `RateColumns.rms_column`. -/
theorem exact_secondary_moment (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (𝒯 : Set ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ t, ∫ ξ, pathVal (weightVec σw u t) (draw Z X a ξ) ^ 2 ∂(standardNormalLaw ι) =
        a ^ 2 / noiseDimension Z X *
          ((weightVec σw u t ⬝ᵥ (noiseProjection Z X *ᵥ weightVec σw u t)) / Fintype.card ι) ∧
      a ^ 2 / noiseDimension Z X *
          ((weightVec σw u t ⬝ᵥ (noiseProjection Z X *ᵥ weightVec σw u t)) / Fintype.card ι) ≤
        a ^ 2 / noiseDimension Z X) ∧
    ∫ ξ, (⨆ t : 𝒯, |pathVal (weightVec σw u t) (draw Z X a ξ)|) ^ 2 ∂(standardNormalLaw ι) ≤
      2 * (a ^ 2 / noiseDimension Z X) ∧
    ∫⁻ ξ, ENNReal.ofReal ((⨆ t : 𝒯, |pathVal (weightVec σw u t) (draw Z X a ξ)|) ^ 2)
      ∂(standardNormalLaw ι) ≤ ENNReal.ofReal (2 * (a ^ 2 / noiseDimension Z X)) ∧
    ∫⁻ ξ, ENNReal.ofReal (rmsSeminorm μ (weightVec σw u) (weightVec_measurable σw hanti u)
        (weightVec_bounds σw hσb u) (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (1 * (a ^ 2 / noiseDimension Z X)) :=
  ⟨fun t ↦ ⟨secondary_point_moment Z X hr a (weightVec σw u t),
      secondary_point_le Z X hr a (weightVec σw u t) (fun _ ↦ hσb _)⟩,
    sup_moment_set Z X hr σw hσb hanti hleft u 𝒯 a ha,
    sup_moment_set_lintegral Z X hr σw hσb hanti hleft u 𝒯 a ha,
    (RateColumns.rms_column Z X hr μ (weightVec σw u) (weightVec_measurable σw hanti u)
      (weightVec_bounds σw hσb u)).2 a ha⟩

/-- **Lemma `lem:exact-secondary-moment` for the indicator weight**
(`λ = ∞`): `exact_secondary_moment` with `indicator_bounds`,
`indicator_antitone`, `indicator_left_continuous`. -/
theorem exact_secondary_moment_indicator (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (u : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) (𝒯 : Set ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ t, ∫ ξ, pathVal (weightVec SmoothInstances.indicatorWeight u t) (draw Z X a ξ) ^ 2
        ∂(standardNormalLaw ι) =
        a ^ 2 / noiseDimension Z X *
          ((weightVec SmoothInstances.indicatorWeight u t ⬝ᵥ
            (noiseProjection Z X *ᵥ weightVec SmoothInstances.indicatorWeight u t)) /
              Fintype.card ι) ∧
      a ^ 2 / noiseDimension Z X *
          ((weightVec SmoothInstances.indicatorWeight u t ⬝ᵥ
            (noiseProjection Z X *ᵥ weightVec SmoothInstances.indicatorWeight u t)) /
              Fintype.card ι) ≤
        a ^ 2 / noiseDimension Z X) ∧
    ∫ ξ, (⨆ t : 𝒯, |pathVal (weightVec SmoothInstances.indicatorWeight u t) (draw Z X a ξ)|) ^ 2
      ∂(standardNormalLaw ι) ≤ 2 * (a ^ 2 / noiseDimension Z X) ∧
    ∫⁻ ξ, ENNReal.ofReal
        ((⨆ t : 𝒯, |pathVal (weightVec SmoothInstances.indicatorWeight u t) (draw Z X a ξ)|) ^ 2)
      ∂(standardNormalLaw ι) ≤ ENNReal.ofReal (2 * (a ^ 2 / noiseDimension Z X)) ∧
    ∫⁻ ξ, ENNReal.ofReal (rmsSeminorm μ (weightVec SmoothInstances.indicatorWeight u)
        (weightVec_measurable _ indicator_antitone u)
        (weightVec_bounds _ indicator_bounds u) (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (1 * (a ^ 2 / noiseDimension Z X)) :=
  exact_secondary_moment Z X hr _ indicator_bounds indicator_antitone indicator_left_continuous
    u a ha 𝒯 μ

/-- **Lemma `lem:exact-secondary-moment` for a continuous weight**
(`λ < ∞`; every `SmoothWeights.Weight`, in particular the quintic weight
`QuinticSmoothing.weight λ`): `exact_secondary_moment` with the fields of the
weight and `weight_left_continuous`. -/
theorem exact_secondary_moment_smooth (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (w : SmoothWeights.Weight) (u : ι → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (𝒯 : Set ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ t, ∫ ξ, pathVal (weightVec w u t) (draw Z X a ξ) ^ 2 ∂(standardNormalLaw ι) =
        a ^ 2 / noiseDimension Z X *
          ((weightVec w u t ⬝ᵥ (noiseProjection Z X *ᵥ weightVec w u t)) / Fintype.card ι) ∧
      a ^ 2 / noiseDimension Z X *
          ((weightVec w u t ⬝ᵥ (noiseProjection Z X *ᵥ weightVec w u t)) / Fintype.card ι) ≤
        a ^ 2 / noiseDimension Z X) ∧
    ∫ ξ, (⨆ t : 𝒯, |pathVal (weightVec w u t) (draw Z X a ξ)|) ^ 2 ∂(standardNormalLaw ι) ≤
      2 * (a ^ 2 / noiseDimension Z X) ∧
    ∫⁻ ξ, ENNReal.ofReal ((⨆ t : 𝒯, |pathVal (weightVec w u t) (draw Z X a ξ)|) ^ 2)
      ∂(standardNormalLaw ι) ≤ ENNReal.ofReal (2 * (a ^ 2 / noiseDimension Z X)) ∧
    ∫⁻ ξ, ENNReal.ofReal (rmsSeminorm μ (weightVec w u) (weightVec_measurable _ w.antitone u)
        (weightVec_bounds _ w.bounds u) (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (1 * (a ^ 2 / noiseDimension Z X)) :=
  exact_secondary_moment Z X hr _ w.bounds w.antitone (weight_left_continuous w) u a ha 𝒯 μ

end RateMoment
end EP

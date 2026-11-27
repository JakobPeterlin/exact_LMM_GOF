import EPOrderedKS
import EPRootCvm

/-! **Theorem `thm:consistency-main` and Corollary `cor:exact-consistency`
for the actual rotations, along a sequence of samples.**

The corollaries of module `EPPower` (`consistency_of_rate`,
`exact_consistency_ks`) and of module `EPKolmogorov`
(`exact_consistency_grid`) are stated for an abstract conditional rejection
probability `prej` that satisfies the power bound.  This module instantiates
them with the conditional rejection probability of the exact test itself:
for sample `m` and outcome `ω`, the probability, over `B` independent
standard Gaussian vectors, that the Monte Carlo `p`-value computed from the
rotations `z_b = ‖z₀‖ Rξ_b/‖Rξ_b‖` exceeds `1/(B+1)`.  The power bounds
`OrderedKS.power_whole_line`, `OrderedKS.power_grid` and `power_bound_rms`
supply the hypothesis `hbound`, so that no step of the two statements is left
to a written instantiation.

The sample size, the designs, the fitted ordering values, the response, the
error variance estimate and the offset may all depend on `m` and `ω`; the
index types of sample `m` are `ι m`, `κ m`, `p m`.

* `rate_of_power`: the bookkeeping step, from a bound `K/(r (Δ/√n)²)` valid
  when `Δ > 0` to `consistency_of_rate` with `τ = Δ₊/√n`.
* `ks_rate`, `grid_rate`, `rms_rate`: the last sentence of Theorem
  `thm:consistency-main` for the whole-line KS statistic, the KS statistic on
  a finite grid and the root-mean-square statistic, each with an arbitrary
  offset (zero for a projected process, `c_F` for `F_E`): if `r τ² → ∞` in
  probability, the conditional probability of `{p̂ > 1/(B+1)}` tends to zero in
  probability.
* `ks_consistency`, `grid_consistency`: Corollary `cor:exact-consistency`
  (a) for a projected process (offset zero) under (P1)–(P3), and (P1-G) for
  the grid statistic, when the residual dimension tends to infinity; the
  primary path is the path of the marks `R y/σ̂` (`norm_eq_ks`,
  `norm_grid_eq`).
* `rms_consistency`: part (b), the root-CvM statistic under its two
  conditions and (P3) (`eLpNorm_eq_rms` identifies the `L²(μ)` norm of the
  path with the root-mean-square statistic of the marks).
* `rho_of_bound`, `ks_offset_consistency`, `rms_offset_consistency`: part
  (c), any offset, when the excess of the primary statistic over the offset
  path, divided by `√n`, stays above some `δ > 0` with probability tending to
  one.
* `minp_rate`, `minp_rate_ks`: the minimum-`p` sentence of the theorem, from
  `power_bound_minp`; `ks_column` supplies the moment hypothesis of a
  whole-line KS column. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace EP
namespace Actual

open ResidualProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels BoundedProcesses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- From a power bound `prej ≤ K/(r (Δ/√n)²)`, valid whenever `Δ > 0`, to
consistency when `r τ² → ∞` in probability, `τ = Δ₊/√n`. -/
theorem rate_of_power (P : Measure Ω) (K : ℝ) (hK : 0 ≤ K) (r n : ℕ → ℝ) (Δ : ℕ → Ω → ℝ)
    (prej : ℕ → Ω → ℝ≥0∞)
    (hpower : ∀ m ω, 0 < Δ m ω → prej m ω ≤
      ENNReal.ofReal (K / (r m * (Δ m ω / Real.sqrt (n m)) ^ 2)))
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω |
      r m * (max (Δ m ω) 0 / Real.sqrt (n m)) ^ 2 < M}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < prej m ω}) atTop (𝓝 0) := by
  refine consistency_of_rate P K hK
    (fun m ω ↦ r m * (max (Δ m ω) 0 / Real.sqrt (n m)) ^ 2) prej ?_ hρ ε hε
  intro m ω hpos
  have hΔ : 0 < Δ m ω := by
    by_contra h
    have hle : Δ m ω ≤ 0 := not_lt.mp h
    rw [max_eq_right hle] at hpos
    simp at hpos
  have hmax : max (Δ m ω) 0 = Δ m ω := max_eq_left hΔ.le
  simpa only [hmax] using hpower m ω hΔ

variable {ι κ p : ℕ → Type*} [∀ m, Fintype (ι m)] [∀ m, Nonempty (ι m)]
  [∀ m, DecidableEq (ι m)] [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)]
  [∀ m, Fintype (p m)] [∀ m, DecidableEq (p m)]

/-- **Theorem `thm:consistency-main`, last sentence, whole-line KS statistic,
actual rotations.**  `τ_m = {T(c + z₀) − T(c)}₊/√n` with `z₀ = R y/σ̂`; if
`r_m τ_m² → ∞` in probability, the conditional probability that the exact
Monte Carlo `p`-value exceeds `1/(B+1)` tends to zero in probability. -/
theorem ks_rate (P : Measure Ω)
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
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
  refine rate_of_power P ((B:ℝ) * 2) (by positivity)
    (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) (fun m ↦ (Fintype.card (ι m) : ℝ))
    (fun m ω ↦ ksSeminorm σw hσb (u m ω)
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
      ksSeminorm σw hσb (u m ω) (c m ω)) _ ?_ hρ ε hε
  intro m ω hΔ
  exact OrderedKS.power_whole_line (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (y m ω)
    (σ m ω) (hσ m ω) (hσy m ω) (c m ω) B hΔ

/-- **Theorem `thm:consistency-main`, last sentence, KS statistic on a finite
grid of thresholds** (the implemented statistic `K_n`; the grid `t m ω` may be
the fitted ordering values), actual rotations. -/
theorem grid_rate (P : Measure Ω) {K : ℕ → Type} [∀ m, Fintype (K m)] [∀ m, Nonempty (K m)]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (t : ∀ m, Ω → K m → ℝ)
    (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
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
  refine rate_of_power P ((B:ℝ) * 2) (by positivity)
    (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) (fun m ↦ (Fintype.card (ι m) : ℝ))
    (fun m ω ↦ finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k))
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
      finiteSeminorm (fun k ↦ weightVec σw (u m ω) (t m ω k)) (c m ω)) _ ?_ hρ ε hε
  intro m ω hΔ
  exact OrderedKS.power_grid (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (t m ω) (y m ω)
    (σ m ω) (hσ m ω) (hσy m ω) (c m ω) B hΔ

/-- **Theorem `thm:consistency-main`, last sentence, root-mean-square (root
CvM) statistic**, for any probability measure `μ m ω` on the thresholds and
measurable weights with values in `[0,1]`, actual rotations. -/
theorem rms_rate (P : Measure Ω)
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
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
  refine rate_of_power P ((B:ℝ) * 1) (by positivity)
    (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) (fun m ↦ (Fintype.card (ι m) : ℝ))
    (fun m ω ↦ rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω)
        (c m ω + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
      rmsSeminorm (μ m ω) (s m ω) (hsm m ω) (hs m ω) (c m ω)) _ ?_ hρ ε hε
  intro m ω hΔ
  exact power_bound_rms (μ m ω) (s m ω) (Z m) (X m) (hr m) (hsm m ω) (hs m ω) (y m ω)
    (σ m ω) (hσ m ω) (hσy m ω) (c m ω) B hΔ

/-! ### Corollary `cor:exact-consistency` (a) for the actual rotations -/

section Corollary

variable {ι' : Type*} [Fintype ι']

/-- The supremum norm of a path that is the path of a mark vector is the
whole-line KS statistic of that mark vector. -/
theorem norm_eq_ks (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (u mk : ι' → ℝ)
    (W : BoundedPath ℝ) (hW : ∀ t, W t = pathVal (weightVec σw u t) mk) :
    ‖W‖ = ksSeminorm σw hσb u mk := by
  rw [lp.norm_eq_ciSup, ksSeminorm_apply]
  congr 1
  funext t
  rw [Real.norm_eq_abs, hW t]

/-- The supremum norm of the values of such a path on a finite grid is the
finite-grid KS statistic of the mark vector. -/
theorem norm_grid_eq {N : ℕ} [Nonempty (Fin N)] (σw : ℝ → ℝ) (u mk : ι' → ℝ)
    (W : BoundedPath ℝ) (hW : ∀ t, W t = pathVal (weightVec σw u t) mk) (g : Fin N → ℝ) :
    ‖FittedGridConsistency.gridValues W g‖ =
      finiteSeminorm (fun k ↦ weightVec σw u (g k)) mk := by
  rw [finiteSeminorm_apply]
  apply le_antisymm
  · have h0 : (0:ℝ) ≤ univ.sup' univ_nonempty
        (fun k ↦ |pathVal (weightVec σw u (g k)) mk|) :=
      (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |pathVal (weightVec σw u (g k)) mk|)
        (Finset.mem_univ (Classical.arbitrary (Fin N))))
    rw [pi_norm_le_iff_of_nonneg h0]
    intro i
    simp only [FittedGridConsistency.gridValues, Real.norm_eq_abs, hW]
    exact Finset.le_sup' (fun k ↦ |pathVal (weightVec σw u (g k)) mk|) (Finset.mem_univ i)
  · apply Finset.sup'_le
    intro k _
    rw [← hW]
    exact FittedGridConsistency.abs_gridValues_le_norm W g k

end Corollary

/-- **Corollary `cor:exact-consistency` (a), whole-line KS statistic, actual
rotations.**  `What m ω` is the primary path of a projected process (offset
zero), given by the marks `R y/σ̂` (`hW`).  Under (P1)–(P3) and a residual
dimension tending to infinity, the conditional probability that the exact
Monte Carlo `p`-value exceeds `1/(B+1)` tends to zero in probability. -/
theorem ks_consistency (P : Measure Ω)
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
    (B : ℕ)
    (What Wstar : ℕ → Ω → BoundedPath ℝ) (mfun : ℕ → Ω → ℝ → ℝ) (tn : ℕ → Ω → ℝ)
    (hW : ∀ m ω t, What m ω t = pathVal (weightVec σw (u m ω) t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (c : ℝ) (hc : 0 < c)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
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
    What Wstar mfun tn c hc hP1 hP2 hP3 _ hrt ((B:ℝ) * 2) (by positivity) _ ?_ ε hε
  intro m ω hpos
  have hn := norm_eq_ks σw hσb (u m ω)
    ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) (What m ω) (hW m ω)
  rw [hn] at hpos ⊢
  have h := OrderedKS.power_whole_line (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (y m ω)
    (σ m ω) (hσ m ω) (hσy m ω) 0 B (by simpa only [zero_add, map_zero, sub_zero] using hpos)
  simpa only [zero_add, map_zero, sub_zero] using h

/-- **Corollary `cor:exact-consistency` (a), KS statistic on the fitted grid
(the implemented `K_n`), actual rotations.**  The grid has one threshold per
observation; (P1-G) is hypothesis `hG`. -/
theorem grid_consistency (P : Measure Ω)
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
    (B : ℕ)
    (What Wstar : ℕ → Ω → BoundedPath ℝ) (mfun : ℕ → Ω → ℝ → ℝ) (tn : ℕ → Ω → ℝ)
    (grid : (m : ℕ) → Ω → Fin (Fintype.card (ι m)) → ℝ)
    (index : (m : ℕ) → Ω → Fin (Fintype.card (ι m)))
    (hW : ∀ m ω t, What m ω t = pathVal (weightVec σw (u m ω) t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (c : ℝ) (hc : 0 < c)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (Fintype.card (ι m))-mfun m ω (tn m ω)|})
      atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (hG : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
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
    What Wstar mfun tn grid index c hc hP1 hP2 hP3 hG _ hrt ((B:ℝ) * 2) (by positivity) _ ?_
    ε hε
  intro m ω hpos
  have hn := norm_grid_eq σw (u m ω)
    ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) (What m ω) (hW m ω) (grid m ω)
  rw [hn] at hpos ⊢
  have h := OrderedKS.power_grid (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω) (grid m ω)
    (y m ω) (σ m ω) (hσ m ω) (hσy m ω) 0 B
    (by simpa only [zero_add, map_zero, sub_zero] using hpos)
  simpa only [zero_add, map_zero, sub_zero] using h

/-! ### Corollary `cor:exact-consistency` (b) and (c) for the actual rotations -/

/-- If `r → ∞` and `Δ/√n ≥ δ > 0` with probability tending to one, then
`r τ² → ∞` in probability, `τ = Δ₊/√n` (the hypothesis `hρ` of `ks_rate`,
`grid_rate` and `rms_rate`). -/
theorem rho_of_bound (P : Measure Ω) (r n : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (δ : ℝ) (hδ : 0 < δ) (Δ : ℕ → Ω → ℝ)
    (hτ : Tendsto (fun m ↦ P {ω | Δ m ω / Real.sqrt (n m) < δ}) atTop (𝓝 0)) (M : ℝ) :
    Tendsto (fun m ↦ P {ω | r m * (max (Δ m ω) 0 / Real.sqrt (n m)) ^ 2 < M})
      atTop (𝓝 0) := by
  have hev : ∀ᶠ m in atTop, |M| / δ ^ 2 + 1 ≤ r m := hr.eventually_ge_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hτ
    (Eventually.of_forall (fun _ ↦ bot_le)) ?_
  filter_upwards [hev] with m hm
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hquot : 0 < Δ m ω / Real.sqrt (n m) := lt_of_lt_of_le hδ hcon
  have hΔ : 0 < Δ m ω := by
    by_contra h
    have hle : Δ m ω ≤ 0 := not_lt.mp h
    have : Δ m ω / Real.sqrt (n m) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (Real.sqrt_nonneg _)
    linarith
  rw [max_eq_left hΔ.le] at hω
  have hsq : δ ^ 2 ≤ (Δ m ω / Real.sqrt (n m)) ^ 2 := pow_le_pow_left₀ hδ.le hcon 2
  have hrpos : 0 < r m := lt_of_lt_of_le (by positivity) hm
  have h1 : (|M| / δ ^ 2 + 1) * δ ^ 2 ≤ r m * (Δ m ω / Real.sqrt (n m)) ^ 2 :=
    mul_le_mul hm hsq (by positivity) hrpos.le
  have h2 : (|M| / δ ^ 2 + 1) * δ ^ 2 = |M| + δ ^ 2 := by
    field_simp
  have h3 : M ≤ |M| := le_abs_self M
  nlinarith [sq_pos_of_pos hδ]

section RootMeanSquare

variable {ι' : Type*} [Fintype ι']

/-- The `L²(μ)` norm of a path that is the path of a mark vector is the
root-mean-square statistic of that mark vector. -/
theorem eLpNorm_eq_rms (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ → ι' → ℝ)
    (hsm : Measurable s) (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1) (mk : ι' → ℝ)
    (W : BoundedPath ℝ) (hW : ∀ t, W t = pathVal (s t) mk) :
    (eLpNorm (fun t ↦ W t) 2 μ).toReal = rmsSeminorm μ s hsm hs mk := by
  have hfun : (fun t ↦ W t) = fun t ↦ (Real.sqrt (Fintype.card ι'))⁻¹ * (s t ⬝ᵥ mk) := by
    funext t
    rw [hW t]
    rfl
  have hmeas : Measurable (fun t ↦ (Real.sqrt (Fintype.card ι'))⁻¹ * (s t ⬝ᵥ mk)) := by
    simp only [dotProduct]
    fun_prop
  have hmem : MemLp (fun t ↦ W t) 2 μ := by
    refine MemLp.of_bound (hfun ▸ hmeas.aestronglyMeasurable) ‖W‖ (ae_of_all _ (fun t ↦ ?_))
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero W t
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  have h2 : (2:ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hint : (∫ a, ‖W a‖ ^ (2:ℝ) ∂μ) =
      ∫ t, ((Real.sqrt (Fintype.card ι'))⁻¹ * (s t ⬝ᵥ mk)) ^ 2 ∂μ := by
    congr 1
    funext t
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, hW t]
    rfl
  rw [hint]
  change _ = Real.sqrt (∫ t, ((Real.sqrt (Fintype.card ι'))⁻¹ * (s t ⬝ᵥ mk)) ^ 2 ∂μ)
  rw [Real.sqrt_eq_rpow (∫ t, ((Real.sqrt (Fintype.card ι'))⁻¹ * (s t ⬝ᵥ mk)) ^ 2 ∂μ), one_div]

end RootMeanSquare

/-- **Corollary `cor:exact-consistency` (b), root-CvM statistic, actual
rotations.**  `What m ω` is the primary path of a projected process (offset
zero), given by the marks `R y/σ̂` (`hW`); `hP1` and `hP2` are the two
root-CvM conditions and `hP3` is (P3). -/
theorem rms_consistency (P : Measure Ω)
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
    (B : ℕ)
    (What Wstar mfun : ℕ → Ω → BoundedPath ℝ)
    (hW : ∀ m ω t, What m ω t = pathVal (s m ω t)
      ((σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)))
    (hmm : ∀ m ω, AEStronglyMeasurable (fun t ↦ mfun m ω t) (μ m ω))
    (c : ℝ)
    (hP1 : Tendsto (fun m ↦ P {ω | eLpNorm (fun t ↦ mfun m ω t) 2 (μ m ω) <
      ENNReal.ofReal (Real.sqrt c)}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖(Real.sqrt (Fintype.card (ι m)))⁻¹ • Wstar m ω - mfun m ω‖}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω - Wstar m ω‖ / Real.sqrt (Fintype.card (ι m))}) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) (hδc : δ < Real.sqrt c)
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
    μ What Wstar mfun hWm hmm c hP1 hP2 hP3 δ hδ hδc _ hrt ((B:ℝ) * 1) (by positivity) _ ?_
    ε hε
  intro m ω hδle
  have hn := eLpNorm_eq_rms (μ m ω) (s m ω) (hsm m ω) (hs m ω)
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
  have h := power_bound_rms (μ m ω) (s m ω) (Z m) (X m) (hr m) (hsm m ω) (hs m ω) (y m ω)
    (σ m ω) (hσ m ω) (hσy m ω) 0 B (by simpa only [zero_add, map_zero, sub_zero] using hpos)
  simpa only [zero_add, map_zero, sub_zero] using h

/-- **Corollary `cor:exact-consistency` (c), whole-line KS statistic, actual
rotations**: any offset `c` (the offset `c_F` of `F_E`); if `r → ∞` and the
excess of the primary statistic over the offset path, divided by `√n`, is at
least `δ > 0` with probability tending to one, the conditional probability of
`{p̂ > 1/(B+1)}` tends to zero in probability. -/
theorem ks_offset_consistency (P : Measure Ω)
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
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
  ks_rate P Z X hr σw hσb hanti hleft u y c σ hσ hσy B
    (rho_of_bound P _ (fun m ↦ (Fintype.card (ι m) : ℝ)) hrt δ hδ _ hτ) ε hε

/-- **Corollary `cor:exact-consistency` (c), root-mean-square statistic,
actual rotations**: any offset `c`. -/
theorem rms_offset_consistency (P : Measure Ω)
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (μ : ℕ → Ω → Measure ℝ) [∀ m ω, IsProbabilityMeasure (μ m ω)]
    (s : ∀ m, Ω → ℝ → ι m → ℝ) (hsm : ∀ m ω, Measurable (s m ω))
    (hs : ∀ m ω t i, 0 ≤ s m ω t i ∧ s m ω t i ≤ 1)
    (y c : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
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
  rms_rate P Z X hr μ s hsm hs y c σ hσ hσy B
    (rho_of_bound P _ (fun m ↦ (Fintype.card (ι m) : ℝ)) hrt δ hδ _ hτ) ε hε

/-! ### The minimum-`p` sentence of Theorem `thm:consistency-main` -/

/-- The measurability and second-moment hypotheses of `power_bound_of_moment`
and `power_bound_minp` hold for a whole-line KS column with `C = 2`
(`OrderedKS.whole_line`). -/
theorem ks_column {ι₀ κ₀ p₀ : Type*} [Fintype ι₀] [Nonempty ι₀] [DecidableEq ι₀]
    [Fintype κ₀] [DecidableEq κ₀] [Fintype p₀] [DecidableEq p₀]
    (Z : Matrix ι₀ κ₀ ℝ) (X : Matrix ι₀ p₀ ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι₀ → ℝ) :
    (∀ a, Measurable (fun ξ ↦ ksSeminorm σw hσb u (draw Z X a ξ))) ∧
    ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (ksSeminorm σw hσb u (draw Z X a ξ) ^ 2)
        ∂(standardNormalLaw ι₀) ≤ ENNReal.ofReal (2 * (a ^ 2 / noiseDimension Z X)) := by
  have hmeas : ∀ a, Measurable (fun ξ ↦ ksSeminorm σw hσb u (draw Z X a ξ)) := by
    intro a
    have : (fun ξ ↦ ksSeminorm σw hσb u (draw Z X a ξ)) =
        fun ξ ↦ ⨆ j, |pathVal (weightVec σw u (ratSeq j)) (draw Z X a ξ)| := by
      funext ξ
      rw [ksSeminorm_apply, sup_real_eq_sup_seq σw hσb hleft u]
    rw [this]
    exact Measurable.iSup (fun j ↦ draw_measurable Z X a _)
  refine ⟨hmeas, fun a ha ↦ ?_⟩
  refine lintegral_sq_le _ _ (hmeas a) a (fun ξ ↦ apply_nonneg _ _) (fun ξ ↦ ?_) _
    (OrderedKS.whole_line Z X hr σw hσb hanti u a ha)
  rw [ksSeminorm_apply]
  exact ciSup_le (fun t ↦ abs_pathVal_draw_le Z X _ (fun i ↦ hσb _) a ha ξ)

/-- **Theorem `thm:consistency-main`, minimum-`p` sentence, actual rotations.**
For the symmetric minimum-`p` rule over the columns `j ∈ J` (each with its own
seminorm statistic and offset, all using the same rotations): if one column
`j₀`, whose statistic has second moment at most `C d²`, has `r τ² → ∞` in
probability, the conditional probability that the rule's `p`-value exceeds
`|J|/(B+1)` tends to zero in probability. -/
theorem minp_rate (P : Measure Ω) {J : Type*} [Fintype J] [Nonempty J]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (T : ∀ m, Ω → J → Seminorm ℝ (ι m → ℝ)) (c : ∀ m, Ω → J → ι m → ℝ) (j₀ : J)
    (C : ℝ) (hC : 0 ≤ C)
    (hmeas : ∀ m ω a, Measurable (fun ξ ↦ T m ω j₀ (draw (Z m) (X m) a ξ)))
    (hmom : ∀ m ω a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (T m ω j₀ (draw (Z m) (X m) a ξ) ^ 2)
      ∂(standardNormalLaw (ι m)) ≤
        ENNReal.ofReal (C * (a ^ 2 / noiseDimension (Z m) (X m))))
    (y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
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
  refine rate_of_power P ((B:ℝ) * C) (mul_nonneg (Nat.cast_nonneg B) hC)
    (fun m ↦ (noiseDimension (Z m) (X m) : ℝ)) (fun m ↦ (Fintype.card (ι m) : ℝ))
    (fun m ω ↦ T m ω j₀ (c m ω j₀ + (σ m ω)⁻¹ • (noiseProjection (Z m) (X m) *ᵥ y m ω)) -
      T m ω j₀ (c m ω j₀)) _ ?_ hρ ε hε
  intro m ω hΔ
  exact power_bound_minp (T m ω) (c m ω) j₀ C hC (Z m) (X m) (hr m) (hmeas m ω) (hmom m ω)
    (y m ω) (σ m ω) (hσ m ω) (hσy m ω) B hΔ

/-- The same when the detecting column is a whole-line KS column (`C = 2`);
its measurability and moment hypotheses are `ks_column`. -/
theorem minp_rate_ks (P : Measure Ω) {J : Type*} [Fintype J] [Nonempty J]
    (Z : ∀ m, Matrix (ι m) (κ m) ℝ) (X : ∀ m, Matrix (ι m) (p m) ℝ)
    (hr : ∀ m, 0 < noiseDimension (Z m) (X m))
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ∀ m, Ω → ι m → ℝ)
    (T : ∀ m, Ω → J → Seminorm ℝ (ι m → ℝ)) (c : ∀ m, Ω → J → ι m → ℝ) (j₀ : J)
    (hT : ∀ m ω, T m ω j₀ = ksSeminorm σw hσb (u m ω))
    (y : ∀ m, Ω → ι m → ℝ) (σ : ℕ → Ω → ℝ) (hσ : ∀ m ω, 0 < σ m ω)
    (hσy : ∀ m ω, ‖WithLp.toLp 2 (noiseProjection (Z m) (X m) *ᵥ y m ω)‖ ^ 2 /
      Fintype.card (ι m) ≤ σ m ω ^ 2)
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
  minp_rate P Z X hr T c j₀ 2 (by norm_num)
    (fun m ω a ↦ by
      rw [hT m ω]
      exact (ks_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω)).1 a)
    (fun m ω a ha ↦ by
      rw [hT m ω]
      exact (ks_column (Z m) (X m) (hr m) σw hσb hanti hleft (u m ω)).2 a ha)
    y σ hσ hσy B hρ ε hε

end Actual
end EP

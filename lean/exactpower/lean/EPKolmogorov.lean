import EPAssembly
import ResidualProcesses.SmoothInstances
import ResidualProcesses.QuinticSmoothing
import ResidualProcesses.FittedGridConsistency

/-! **Kolmogorov–Smirnov statistics in Theorem `thm:consistency-main`.**

The supremum case of Lemma `lem:exact-secondary-moment` in module
`EPSupTransfer` is stated for a finite threshold set containing an anchor
threshold.  This module removes both restrictions, as the written proof does
("by monotone convergence it suffices to take `𝒯` finite, and we may add to
it a threshold `t₀` ... where `s_{t₀} = 0`"):

* `sup_moment_finite`: any finite threshold set with pairwise comparable
  weight vectors in `[0,1]^n`; the anchor is the zero weight vector, which is
  comparable with every such vector;
* `sup_moment_seq`: a countable threshold set, enumerated by a sequence
  (repetitions allowed), by dominated (here: monotone and bounded)
  convergence of the finite maxima;
* `sup_real_eq_sup_rat`, `ks_moment`: the whole-line supremum
  `sup_{t ∈ ℝ} |w(t)|` for weights `σ(u_i − t)` with `σ` nonincreasing with
  values in `[0,1]` and left-continuous, so that the path is right-continuous
  in `t` and its supremum over `ℝ` equals its supremum over the rationals.
  Both weights of the paper qualify: the indicator weight
  (`indicator_left_continuous`) and every continuous weight, in particular the
  quintic weight (`QuinticSmoothing.weight`, `weight_left_continuous`);
* `ksSeminorm`, `power_bound_ks`: Theorem `thm:consistency-main` for the
  whole-line KS statistic `T_KS` of the paper;
* `finiteSeminorm`, `power_bound_finite`: the same for the supremum over
  any finite set of thresholds, in particular the grid statistic `K_n`
  (threshold set the fitted ordering values) at any scale;
* `exact_consistency_grid`: Corollary `cor:exact-consistency` (a) for the
  grid statistic `K_n` at a finite scale under (P1)–(P3) and (P1-G);
* `quintic_deriv_formula`, `quintic_lipschitz`, `quintic_visibility`: the
  derivative `−30λ(λx)²(1 − λx)²` of the quintic weight on `(0, 1/λ)`, its
  Lipschitz constant `15λ/8` and the visibility bound in the discussion of
  (P1-G); `p1g_of_quintic`: (P1-G) from `λ|g_n − t_n| → 0` in probability and
  `n⁻¹ Σ_i |ê_i| = O_p(1)`; `p1g_transfer`: given (P3), (P1-G) for `Ŵ` is
  equivalent to the same condition for `W*`;
* `profiled_sigma_ge`: the ML/REML profiled error variance satisfies the
  hypothesis `σ̂² ≥ ‖R y‖²/n` of the power bounds.

The cited Sudakov–Fernique inequality enters for every finite index set
(`SudakovFerniqueFinite`), the Gaussian Poincaré inequality as before. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace EP

open ResidualProcesses Matrix GaussianSubspaces ProjectedLikelihood RandomLMMKernels

/-- **Cited theorem, not formalised**: the Sudakov–Fernique comparison
`SudakovFerniqueBM` for every finite (nonempty) index set. -/
def SudakovFerniqueFinite (ι : Type*) [Fintype ι] : Prop :=
  ∀ (K : Type) [Fintype K] [Nonempty K], SudakovFerniqueBM ι K

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- The value at one threshold, with weight vector `s`, of the path of the
mark vector `m`: `n^{-1/2} sᵀ m`. -/
noncomputable def pathVal (s m : ι → ℝ) : ℝ := (Real.sqrt (Fintype.card ι))⁻¹ * (s ⬝ᵥ m)

/-- The exact secondary mark vector `z = a Rξ/‖Rξ‖`. -/
noncomputable def draw (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (a : ℝ) (ξ : ι → ℝ) : ι → ℝ :=
  (a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)

omit [DecidableEq ι] in
theorem abs_pathVal_le (s m : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    |pathVal s m| ≤ (Real.sqrt (Fintype.card ι))⁻¹ * ∑ i, |m i| := by
  unfold pathVal
  rw [abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (hs i).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hs i).2

theorem draw_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (a : ℝ) (s : ι → ℝ) :
    Measurable (fun ξ ↦ |pathVal s (draw Z X a ξ)|) := by
  unfold pathVal draw
  simp only [dotProduct]
  fun_prop

theorem abs_pathVal_draw_le [Nonempty ι] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (a : ℝ) (ha : 0 ≤ a) (ξ : ι → ℝ) :
    |pathVal s (draw Z X a ξ)| ≤ a :=
  point_abs_le Z X s hs a ha ξ

/-- Adjoining a threshold whose value is below every other value does not
change a finite maximum. -/
theorem sup'_option {K : Type*} [Fintype K] [Nonempty K] (f : Option K → ℝ)
    (h : ∀ k, f none ≤ f (some k)) :
    univ.sup' univ_nonempty f = univ.sup' univ_nonempty (fun k ↦ f (some k)) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro o _
    cases o with
    | none =>
      obtain ⟨k⟩ := (inferInstance : Nonempty K)
      exact (h k).trans (Finset.le_sup' (fun k ↦ f (some k)) (Finset.mem_univ k))
    | some k => exact Finset.le_sup' (fun k ↦ f (some k)) (Finset.mem_univ k)
  · apply Finset.sup'_le
    intro k _
    exact Finset.le_sup' f (Finset.mem_univ (some k))

/-- **Supremum case of Lemma `lem:exact-secondary-moment`, any finite
threshold set**: pairwise comparable weight vectors in `[0,1]^n`, no anchor
threshold required. -/
theorem sup_moment_finite [Nonempty ι] (hSF : SudakovFerniqueFinite ι) (hP : GaussianPoincare ι)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    {K : Type} [Fintype K] [Nonempty K] (s : K → ι → ℝ) (hs : ∀ k i, 0 ≤ s k i ∧ s k i ≤ 1)
    (hcomp : ∀ k l, (∀ i, s k i ≤ s l i) ∨ ∀ i, s l i ≤ s k i) (a : ℝ) (ha : 0 ≤ a) :
    ∫ ξ, (univ.sup' univ_nonempty (fun k ↦ |pathVal (s k) (draw Z X a ξ)|)) ^ 2
      ∂(standardNormalLaw ι) ≤ (1 + 8 / Real.pi) * (a ^ 2 / noiseDimension Z X) := by
  set s' : Option K → ι → ℝ := fun o ↦ match o with
    | none => 0
    | some k => s k
  have hs' : ∀ o i, 0 ≤ s' o i ∧ s' o i ≤ 1 := by
    intro o i
    cases o with
    | none => simp [s']
    | some k => exact hs k i
  have hcomp' : ∀ o o', (∀ i, s' o i ≤ s' o' i) ∨ ∀ i, s' o' i ≤ s' o i := by
    intro o o'
    cases o with
    | none => exact Or.inl (fun i ↦ by simpa [s'] using (hs' o' i).1)
    | some k =>
      cases o' with
      | none => exact Or.inr (fun i ↦ by simpa [s'] using (hs k i).1)
      | some l => exact hcomp k l
  have h := sup_moment_comparable (hSF (Option K)) hP Z X hr s' hs' hcomp' none rfl a ha
  refine le_of_eq_of_le ?_ h
  congr 1
  funext ξ
  congr 1
  have := sup'_option (fun o ↦ |(Real.sqrt (Fintype.card ι))⁻¹ * (s' o ⬝ᵥ
    ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))|)
    (fun k ↦ by simp only [s', zero_dotProduct, mul_zero, abs_zero]; exact abs_nonneg _)
  rw [this]
  rfl

/-- **Supremum case of Lemma `lem:exact-secondary-moment`, countable
threshold set** (enumerated by a sequence `e`, repetitions allowed): the
reduction to finite sets by monotone convergence. -/
theorem sup_moment_seq [Nonempty ι] (hSF : SudakovFerniqueFinite ι) (hP : GaussianPoincare ι)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (e : ℕ → ι → ℝ) (hs : ∀ j i, 0 ≤ e j i ∧ e j i ≤ 1)
    (hcomp : ∀ j l, (∀ i, e j i ≤ e l i) ∨ ∀ i, e l i ≤ e j i) (a : ℝ) (ha : 0 ≤ a) :
    ∫ ξ, (⨆ j, |pathVal (e j) (draw Z X a ξ)|) ^ 2 ∂(standardNormalLaw ι) ≤
      (1 + 8 / Real.pi) * (a ^ 2 / noiseDimension Z X) := by
  set f : ℕ → (ι → ℝ) → ℝ := fun j ξ ↦ |pathVal (e j) (draw Z X a ξ)|
  set T : ℕ → (ι → ℝ) → ℝ := fun m ξ ↦
    univ.sup' univ_nonempty (fun k : Fin (m + 1) ↦ f k.val ξ)
  have hf0 : ∀ j ξ, 0 ≤ f j ξ := fun j ξ ↦ abs_nonneg _
  have hfa : ∀ j ξ, f j ξ ≤ a := fun j ξ ↦ abs_pathVal_draw_le Z X (e j) (hs j) a ha ξ
  have hbf : ∀ ξ, BddAbove (Set.range (fun j ↦ f j ξ)) :=
    fun ξ ↦ ⟨a, by rintro _ ⟨j, rfl⟩; exact hfa j ξ⟩
  have hT0 : ∀ m ξ, 0 ≤ T m ξ := fun m ξ ↦
    (hf0 0 ξ).trans (Finset.le_sup' (fun k : Fin (m + 1) ↦ f k.val ξ) (Finset.mem_univ 0))
  have hTa : ∀ m ξ, T m ξ ≤ a := fun m ξ ↦ Finset.sup'_le _ _ (fun k _ ↦ hfa k.val ξ)
  have hmono : ∀ ξ, Monotone (fun m ↦ T m ξ) := by
    intro ξ m m' hmm
    apply Finset.sup'_le
    intro k _
    exact Finset.le_sup'_of_le (fun k : Fin (m' + 1) ↦ f k.val ξ)
      (Finset.mem_univ ⟨k.val, by omega⟩) le_rfl
  have hbT : ∀ ξ, BddAbove (Set.range (fun m ↦ T m ξ)) :=
    fun ξ ↦ ⟨a, by rintro _ ⟨m, rfl⟩; exact hTa m ξ⟩
  have hsup : ∀ ξ, ⨆ m, T m ξ = ⨆ j, f j ξ := by
    intro ξ
    apply le_antisymm
    · exact ciSup_le (fun m ↦ Finset.sup'_le _ _ (fun k _ ↦ le_ciSup (hbf ξ) k.val))
    · refine ciSup_le (fun j ↦ ?_)
      refine le_trans ?_ (le_ciSup (hbT ξ) j)
      exact Finset.le_sup'_of_le (fun k : Fin (j + 1) ↦ f k.val ξ)
        (Finset.mem_univ (Fin.last j)) (by simp)
  have hlim : ∀ ξ, Tendsto (fun m ↦ T m ξ ^ 2) atTop (𝓝 ((⨆ j, f j ξ) ^ 2)) := by
    intro ξ
    have h := tendsto_atTop_ciSup (hmono ξ) (hbT ξ)
    rw [hsup ξ] at h
    exact h.pow 2
  have hTm : ∀ m, Measurable (T m) := by
    intro m
    have : T m = univ.sup' univ_nonempty (fun k : Fin (m + 1) ↦ f k.val) := by
      funext ξ
      simp only [T, Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' _ (fun k _ ↦ draw_measurable Z X a (e k.val))
  have hdom := tendsto_integral_of_dominated_convergence (μ := standardNormalLaw ι)
    (F := fun m ξ ↦ T m ξ ^ 2) (f := fun ξ ↦ (⨆ j, f j ξ) ^ 2) (fun _ ↦ a ^ 2)
    (fun m ↦ ((hTm m).pow_const 2).aestronglyMeasurable) (integrable_const _)
    (fun m ↦ ae_of_all _ (fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hT0 m ξ) (hTa m ξ) 2))
    (ae_of_all _ hlim)
  refine le_of_tendsto' hdom (fun m ↦ ?_)
  have h := sup_moment_finite hSF hP Z X hr (K := Fin (m + 1)) (fun k ↦ e k.val)
    (fun k ↦ hs k.val) (fun k l ↦ hcomp k.val l.val) a ha
  exact h

/-! ### Moments in the form used by Theorem `thm:exact-power` -/

/-- A measurable statistic of the draw with values in `[0, a]` and real second
moment at most `M` has the same bound in the `ℝ≥0∞` form of hypothesis `hM`
of `exact_power_i`. -/
theorem lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : Measurable f) (a : ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hfa : ∀ ω, f ω ≤ a) (M : ℝ)
    (hM : ∫ ω, f ω ^ 2 ∂P ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal M := by
  have hint : Integrable (fun ω ↦ f ω ^ 2) P :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (a ^ 2)
      (ae_of_all _ (fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hf0 ω) (hfa ω) 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun ω ↦ sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hM

/-- **Assembly of Theorem `thm:consistency-main`** for any seminorm statistic
`T` of the mark vector whose value at the exact draw is measurable and has
second moment at most `C d²`: `P(p̂ > 1/(B+1)) ≤ B C/(r τ²)`. -/
theorem power_bound_of_moment [Nonempty ι] (T : Seminorm ℝ (ι → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (hmeas : ∀ a, Measurable (fun ξ ↦ T (draw Z X a ξ)))
    (hmom : ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (T (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (C * (a ^ 2 / noiseDimension Z X)))
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hσy : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2)
    (c : ι → ℝ) (B : ℕ) (hΔ : 0 < T (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (T (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ T (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (B * C / (noiseDimension Z X *
        ((T (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T c) / Real.sqrt (Fintype.card ι)) ^ 2)) := by
  set a := ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ with ha_def
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hσ.le
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hr' : (0:ℝ) < noiseDimension Z X := by exact_mod_cast hr
  set Pm := Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)
  set z : Fin B → (Fin B → ι → ℝ) → ι → ℝ := fun b ξs ↦ draw Z X a (ξs b)
  have hm : ∀ b, AEMeasurable (fun ξs ↦ T (z b ξs)) Pm := fun b ↦
    ((hmeas a).comp (measurable_pi_apply b)).aemeasurable
  have hd : a ^ 2 / (noiseDimension Z X : ℝ) ≤ Fintype.card ι / (noiseDimension Z X : ℝ) := by
    have h := radius_sq_le (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2) (σ ^ 2)
      (noiseDimension Z X) (Fintype.card ι) (by positivity) hr' hn hσy
    calc a ^ 2 / (noiseDimension Z X : ℝ)
        = ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / (σ ^ 2 * noiseDimension Z X) := by
          rw [ha_def, div_pow, div_div]
      _ ≤ _ := h
  have hM : ∀ b, ∫⁻ ξs, ENNReal.ofReal (T (z b ξs) ^ 2) ∂Pm ≤
      ENNReal.ofReal (C * (a ^ 2 / noiseDimension Z X)) := by
    intro b
    have hmp := measurePreserving_eval (fun _ : Fin B ↦ standardNormalLaw ι) b
    have hf : Measurable (fun ξ : ι → ℝ ↦ ENNReal.ofReal (T (draw Z X a ξ) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hmeas a).pow_const 2)
    exact le_of_eq_of_le (hmp.lintegral_comp hf) (hmom a ha)
  exact exact_power_ii Pm T c (σ⁻¹ • (noiseProjection Z X *ᵥ y)) B z hm
    C (a ^ 2 / noiseDimension Z X) (noiseDimension Z X) (Fintype.card ι)
    hC hr' hn hd hM hΔ

/-- Some secondary statistic reaching the primary one puts the Monte Carlo
`p`-value above `1/(B+1)`. -/
theorem pvalue_gt_of_reach {Ξ : Type*} (B : ℕ) (T₀ : ℝ) (S : Ξ → ℝ) (ξs : Fin B → Ξ)
    (h : ∃ b, T₀ ≤ S (ξs b)) : 1 / ((B:ℝ) + 1) < Consistency.mcPValue B T₀ S ξs := by
  classical
  obtain ⟨b, hb⟩ := h
  unfold Consistency.mcPValue
  have hpos : 0 < ((Finset.univ : Finset (Fin B)).filter (fun b ↦ T₀ ≤ S (ξs b))).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  apply div_lt_div_of_pos_right _ (by positivity)
  have : (1:ℝ) ≤ ((Finset.univ : Finset (Fin B)).filter (fun b ↦ T₀ ≤ S (ξs b))).card := by
    exact_mod_cast hpos
  linarith

/-- **The minimum-`p` sentence of Theorem `thm:consistency-main`, finite-sample
part**: for the symmetric minimum-`p` rule over columns `j ∈ J`, each with its
own seminorm statistic `T_j` (process, statistic and scale) and offset `c_j`,
all using the same exact draws, the probability that the rule's `p`-value
exceeds `|J|/(B+1)` is at most the power bound `B C/(r τ²)` of any single
column `j₀` whose statistic has second moment at most `C d²`
(`exact_power_iii` with `power_bound_of_moment`). -/
theorem power_bound_minp [Nonempty ι] {J : Type*} [Fintype J] [Nonempty J]
    (T : J → Seminorm ℝ (ι → ℝ)) (c : J → ι → ℝ) (j₀ : J) (C : ℝ) (hC : 0 ≤ C)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (hmeas : ∀ a, Measurable (fun ξ ↦ T j₀ (draw Z X a ξ)))
    (hmom : ∀ a, 0 ≤ a → ∫⁻ ξ, ENNReal.ofReal (T j₀ (draw Z X a ξ) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal (C * (a ^ 2 / noiseDimension Z X)))
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hσy : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2) (B : ℕ)
    (hΔ : 0 < T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs |
      (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B
        (fun j ↦ T j (c j + σ⁻¹ • (noiseProjection Z X *ᵥ y)),
          fun b j ↦ T j (c j + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)))} ≤
      ENNReal.ofReal (B * C / (noiseDimension Z X *
        ((T j₀ (c j₀ + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - T j₀ (c j₀)) /
          Real.sqrt (Fintype.card ι)) ^ 2)) := by
  have h3 := exact_power_iii (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) B
    (fun _ j ↦ T j (c j + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
    (fun ξs b j ↦ T j (c j + draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b)))
    j₀
  have h2 := power_bound_of_moment (T j₀) C hC Z X hr hmeas hmom y σ hσ hσy (c j₀) B hΔ
  refine h3.trans (le_trans (measure_mono (fun ξs hξs ↦ ?_)) h2)
  exact pvalue_gt_of_reach B _ _ _ hξs

/-! ### Any finite threshold set: the grid statistic `K_n` -/

section Finite

variable {K : Type} [Fintype K] [Nonempty K]

/-- The supremum statistic over a finite threshold set with weight vectors
`s_k`, as a seminorm on mark vectors (the same function as `supSeminorm`). -/
noncomputable def finiteSeminorm (s : K → ι → ℝ) : Seminorm ℝ (ι → ℝ) := supSeminorm s

omit [DecidableEq ι] in
theorem finiteSeminorm_apply (s : K → ι → ℝ) (m : ι → ℝ) :
    finiteSeminorm s m = univ.sup' univ_nonempty (fun k ↦ |pathVal (s k) m|) := rfl

/-- **Theorem `thm:consistency-main` for the supremum over any finite set of
thresholds** (no order and no anchor threshold needed), in particular for
the grid statistic `K_n` at any scale: the threshold set is the set of fitted
ordering values `u_k` and `s_k = (σ(u_i − u_k))_i`. -/
theorem power_bound_finite [Nonempty ι] (hSF : SudakovFerniqueFinite ι) (hP : GaussianPoincare ι)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (s : K → ι → ℝ) (hs : ∀ k i, 0 ≤ s k i ∧ s k i ≤ 1)
    (hcomp : ∀ k l, (∀ i, s k i ≤ s l i) ∨ ∀ i, s l i ≤ s k i)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hσy : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2)
    (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < finiteSeminorm s (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - finiteSeminorm s c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (finiteSeminorm s (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ finiteSeminorm s (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (B * (1 + 8 / Real.pi) / (noiseDimension Z X *
        ((finiteSeminorm s (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - finiteSeminorm s c) /
          Real.sqrt (Fintype.card ι)) ^ 2)) := by
  have hmeas : ∀ a, Measurable (fun ξ ↦ finiteSeminorm s (draw Z X a ξ)) := by
    intro a
    have : (fun ξ ↦ finiteSeminorm s (draw Z X a ξ)) =
        univ.sup' univ_nonempty (fun k ξ ↦ |pathVal (s k) (draw Z X a ξ)|) := by
      funext ξ
      rw [finiteSeminorm_apply, Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' _ (fun k _ ↦ draw_measurable Z X a (s k))
  refine power_bound_of_moment (finiteSeminorm s) (1 + 8 / Real.pi) (by positivity) Z X hr hmeas
    (fun a ha ↦ ?_) y σ hσ hσy c B hΔ
  refine lintegral_sq_le _ _ (hmeas a) a (fun ξ ↦ apply_nonneg _ _) (fun ξ ↦ ?_) _
    (sup_moment_finite hSF hP Z X hr s hs hcomp a ha)
  rw [finiteSeminorm_apply]
  exact Finset.sup'_le _ _ (fun k _ ↦ abs_pathVal_draw_le Z X (s k) (hs k) a ha ξ)

end Finite

/-! ### The whole-line Kolmogorov–Smirnov statistic -/

section WholeLine

/-- The weight vector `σ(u_i − t)` at threshold `t` for ordering values `u`. -/
noncomputable def weightVec (σ : ℝ → ℝ) (u : ι → ℝ) (t : ℝ) : ι → ℝ := fun i ↦ σ (u i - t)

omit [Fintype ι] [DecidableEq ι] in
theorem weightVec_comparable (σ : ℝ → ℝ) (hanti : Antitone σ) (u : ι → ℝ) (t t' : ℝ) :
    (∀ i, weightVec σ u t i ≤ weightVec σ u t' i) ∨ ∀ i, weightVec σ u t' i ≤ weightVec σ u t i := by
  rcases le_total t t' with h | h
  · exact Or.inl (fun i ↦ hanti (by linarith))
  · exact Or.inr (fun i ↦ hanti (by linarith))

omit [DecidableEq ι] in
/-- For a left-continuous weight `σ` the path `t ↦ n^{-1/2} Σ_i σ(u_i − t) m_i`
is right-continuous. -/
theorem path_right_continuous (σ : ℝ → ℝ) (hleft : ∀ x, ContinuousWithinAt σ (Set.Iic x) x)
    (u m : ι → ℝ) (t : ℝ) :
    Tendsto (fun t' ↦ |pathVal (weightVec σ u t') m|) (𝓝[Set.Ici t] t)
      (𝓝 |pathVal (weightVec σ u t) m|) := by
  have hi : ∀ i, Tendsto (fun t' ↦ σ (u i - t')) (𝓝[Set.Ici t] t) (𝓝 (σ (u i - t))) := by
    intro i
    have h := (hleft (u i - t)).comp (continuous_const.sub continuous_id).continuousWithinAt
      (show Set.MapsTo (fun t' : ℝ ↦ u i - t') (Set.Ici t) (Set.Iic (u i - t)) from
        fun x hx ↦ by simp only [Set.mem_Ici, Set.mem_Iic] at hx ⊢; linarith)
    exact h
  have hsum : Tendsto (fun t' ↦ ∑ i, σ (u i - t') * m i) (𝓝[Set.Ici t] t)
      (𝓝 (∑ i, σ (u i - t) * m i)) :=
    tendsto_finsetSum _ (fun i _ ↦ (hi i).mul_const _)
  exact (hsum.const_mul _).abs

omit [DecidableEq ι] in
/-- **The whole-line supremum is a supremum over a countable set**: for a
nonincreasing weight with values in `[0,1]` that is left-continuous (the
indicator weight and every continuous weight), the supremum of the absolute
path over `ℝ` equals its supremum over the rationals. -/
theorem sup_real_eq_sup_rat (σ : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1)
    (hleft : ∀ x, ContinuousWithinAt σ (Set.Iic x) x) (u m : ι → ℝ) :
    ⨆ t : ℝ, |pathVal (weightVec σ u t) m| = ⨆ q : ℚ, |pathVal (weightVec σ u q) m| := by
  set g : ℝ → ℝ := fun t ↦ |pathVal (weightVec σ u t) m|
  have hb : ∀ t, g t ≤ (Real.sqrt (Fintype.card ι))⁻¹ * ∑ i, |m i| :=
    fun t ↦ abs_pathVal_le _ m (fun i ↦ hσb _)
  have hbR : BddAbove (Set.range g) := ⟨_, by rintro _ ⟨t, rfl⟩; exact hb t⟩
  have hbQ : BddAbove (Set.range (fun q : ℚ ↦ g q)) := ⟨_, by rintro _ ⟨q, rfl⟩; exact hb q⟩
  apply le_antisymm
  · refine ciSup_le (fun t ↦ le_of_forall_pos_lt_add (fun ε hε ↦ ?_))
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (path_right_continuous σ hleft u m t) ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ by linarith)
    have hd := hball (show (q:ℝ) ∈ Set.Ici t from le_of_lt hq1)
      (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq] at hd
    have h1 := le_ciSup hbQ q
    have h2 := (abs_sub_lt_iff.mp hd).2
    change g t < (⨆ q : ℚ, g q) + ε
    linarith
  · exact ciSup_le (fun q ↦ le_ciSup hbR (q:ℝ))

omit [DecidableEq ι] in
theorem bddAbove_path (σ : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1) (u m : ι → ℝ) :
    BddAbove (Set.range (fun t ↦ |pathVal (weightVec σ u t) m|)) :=
  ⟨_, by rintro _ ⟨t, rfl⟩; exact abs_pathVal_le _ m (fun i ↦ hσb _)⟩

/-- The rationals, enumerated. -/
noncomputable def ratSeq (j : ℕ) : ℝ := (((Denumerable.eqv ℚ).symm j : ℚ) : ℝ)

omit [DecidableEq ι] in
theorem sup_real_eq_sup_seq (σ : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1)
    (hleft : ∀ x, ContinuousWithinAt σ (Set.Iic x) x) (u m : ι → ℝ) :
    ⨆ t : ℝ, |pathVal (weightVec σ u t) m| = ⨆ j, |pathVal (weightVec σ u (ratSeq j)) m| := by
  rw [sup_real_eq_sup_rat σ hσb hleft u m]
  have hs : Function.Surjective (fun j : ℕ ↦ ((Denumerable.eqv ℚ).symm j : ℚ)) :=
    (Denumerable.eqv ℚ).symm.surjective
  show sSup (Set.range _) = sSup (Set.range ((fun q : ℚ ↦ |pathVal (weightVec σ u q) m|) ∘
    (fun j : ℕ ↦ ((Denumerable.eqv ℚ).symm j : ℚ))))
  rw [hs.range_comp]

/-- **Supremum case of Lemma `lem:exact-secondary-moment` for the whole-line
KS statistic** `T_KS(w) = sup_{t ∈ ℝ} |w(t)|`: `E T_KS(w_z)² ≤ (1 + 8/π) d²`
for a nonincreasing, left-continuous weight with values in `[0,1]`. -/
theorem ks_moment [Nonempty ι] (hSF : SudakovFerniqueFinite ι) (hP : GaussianPoincare ι)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σ : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1) (hanti : Antitone σ)
    (hleft : ∀ x, ContinuousWithinAt σ (Set.Iic x) x) (u : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    ∫ ξ, (⨆ t : ℝ, |pathVal (weightVec σ u t) (draw Z X a ξ)|) ^ 2 ∂(standardNormalLaw ι) ≤
      (1 + 8 / Real.pi) * (a ^ 2 / noiseDimension Z X) := by
  simp_rw [sup_real_eq_sup_seq σ hσb hleft u]
  exact sup_moment_seq hSF hP Z X hr (fun j ↦ weightVec σ u (ratSeq j))
    (fun j i ↦ hσb _) (fun j l ↦ weightVec_comparable σ hanti u _ _) a ha

/-- The whole-line Kolmogorov–Smirnov statistic `m ↦ sup_{t ∈ ℝ} |w_m(t)|`
of the path with weights `σ(u_i − t)`, as a seminorm on mark vectors. -/
noncomputable def ksSeminorm (σ : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1) (u : ι → ℝ) :
    Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun m ↦ ⨆ t : ℝ, |pathVal (weightVec σ u t) m|)
    (by
      intro x y
      refine ciSup_le (fun t ↦ ?_)
      have h : pathVal (weightVec σ u t) (x + y) =
          pathVal (weightVec σ u t) x + pathVal (weightVec σ u t) y := by
        unfold pathVal
        rw [dotProduct_add, mul_add]
      rw [h]
      exact (abs_add_le _ _).trans (add_le_add (le_ciSup (bddAbove_path σ hσb u x) t)
        (le_ciSup (bddAbove_path σ hσb u y) t)))
    (by
      intro c x
      rw [Real.norm_eq_abs, Real.mul_iSup_of_nonneg (abs_nonneg c)]
      congr 1
      funext t
      unfold pathVal
      rw [dotProduct_smul, smul_eq_mul, ← abs_mul]
      ring_nf)

omit [DecidableEq ι] in
theorem ksSeminorm_apply (σ : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1) (u m : ι → ℝ) :
    ksSeminorm σ hσb u m = ⨆ t : ℝ, |pathVal (weightVec σ u t) m| := rfl

/-- **Main-text Theorem `thm:consistency-main` for the whole-line
Kolmogorov–Smirnov statistic** `T_KS` of the paper, with weights
`σ(û_i − t)` for a nonincreasing, left-continuous weight with values in
`[0,1]` (the indicator weight, `indicator_left_continuous`, and every
continuous weight, `weight_left_continuous`):
`P(p̂ > 1/(B+1) | y) ≤ B (1 + 8/π)/(r τ²)`, under the two cited theorems. -/
theorem power_bound_ks [Nonempty ι] (hSF : SudakovFerniqueFinite ι) (hP : GaussianPoincare ι)
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hσy : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2)
    (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - ksSeminorm σw hσb u c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ ksSeminorm σw hσb u (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (B * (1 + 8 / Real.pi) / (noiseDimension Z X *
        ((ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - ksSeminorm σw hσb u c) /
          Real.sqrt (Fintype.card ι)) ^ 2)) := by
  have hmeas : ∀ a, Measurable (fun ξ ↦ ksSeminorm σw hσb u (draw Z X a ξ)) := by
    intro a
    have : (fun ξ ↦ ksSeminorm σw hσb u (draw Z X a ξ)) =
        fun ξ ↦ ⨆ j, |pathVal (weightVec σw u (ratSeq j)) (draw Z X a ξ)| := by
      funext ξ
      rw [ksSeminorm_apply, sup_real_eq_sup_seq σw hσb hleft u]
    rw [this]
    exact Measurable.iSup (fun j ↦ draw_measurable Z X a _)
  refine power_bound_of_moment (ksSeminorm σw hσb u) (1 + 8 / Real.pi) (by positivity) Z X hr
    hmeas (fun a ha ↦ ?_) y σ hσ hσy c B hΔ
  refine lintegral_sq_le _ _ (hmeas a) a (fun ξ ↦ apply_nonneg _ _) (fun ξ ↦ ?_) _
    (ks_moment hSF hP Z X hr σw hσb hanti hleft u a ha)
  rw [ksSeminorm_apply]
  exact ciSup_le (fun t ↦ abs_pathVal_draw_le Z X _ (fun i ↦ hσb _) a ha ξ)

/-! ### The two weights of the paper -/

/-- The indicator weight `σ_∞(x) = 1{x ≤ 0}` is left-continuous (so its
paths are right-continuous in the threshold), nonincreasing, with values in
`[0,1]`. -/
theorem indicator_left_continuous (x : ℝ) :
    ContinuousWithinAt SmoothInstances.indicatorWeight (Set.Iic x) x := by
  by_cases hx : x ≤ 0
  · have h : Set.EqOn SmoothInstances.indicatorWeight (fun _ ↦ 1) (Set.Iic x) := by
      intro y hy
      simp only [Set.mem_Iic] at hy
      simp [SmoothInstances.indicatorWeight, show y ≤ 0 by linarith]
    refine (continuousWithinAt_const.congr h ?_)
    simp [SmoothInstances.indicatorWeight, hx]
  · push Not at hx
    have hev : SmoothInstances.indicatorWeight =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [SmoothInstances.indicatorWeight, not_le.mpr hy]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

theorem indicator_antitone : Antitone SmoothInstances.indicatorWeight := by
  intro x y hxy
  unfold SmoothInstances.indicatorWeight
  by_cases hy : y ≤ 0
  · simp [hy, show x ≤ 0 by linarith]
  · simp only [hy, ite_false]
    split_ifs <;> norm_num

theorem indicator_bounds (x : ℝ) :
    0 ≤ SmoothInstances.indicatorWeight x ∧ SmoothInstances.indicatorWeight x ≤ 1 := by
  unfold SmoothInstances.indicatorWeight
  split_ifs <;> norm_num

/-- Every continuous weight of the project (`SmoothWeights.Weight`, for example
the quintic weight `QuinticSmoothing.weight λ`) is left-continuous. -/
theorem weight_left_continuous (w : SmoothWeights.Weight) (x : ℝ) :
    ContinuousWithinAt w (Set.Iic x) x :=
  w.continuous.continuousWithinAt

/-- The quintic weight of the paper at every finite scale `λ > 0` is
continuous, hence left-continuous, nonincreasing, with values in `[0,1]`. -/
theorem quintic_left_continuous (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    ContinuousWithinAt (QuinticSmoothing.weight lam hlam) (Set.Iic x) x :=
  weight_left_continuous _ x

end WholeLine

/-! ### Corollary `cor:exact-consistency` (a) for the grid statistic `K_n` -/

section Grid

open BoundedProcesses FittedGridConsistency

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Corollary `cor:exact-consistency` (a), grid statistic `K_n` at a finite
scale.**  Under (P1)–(P3) and (P1-G) (visibility on the data-dependent grid
`grid m ω` of `N m` points, through the witness `index m ω`) for an `O`-type
process (offset zero, `τ = K_n(Ŵ)/√n` with `K_n(w) = max_k |w(g_k)|`, the
supremum norm of `gridValues`), the growth of the primary grid statistic
`FittedGridConsistency.primary_grid_statistic_diverges` and the power bound
(`power_bound_finite`, `K = B C_KS`) give: the conditional probability of
`{p̂ > 1/(B+1)}` tends to zero in probability whenever `r → ∞`. -/
theorem exact_consistency_grid {I : Type*} (P : Measure Ω) (N : ℕ → ℕ) (hN : ∀ m, 0 < N m)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ)
    (tn : ℕ → Ω → I) (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0))
    (hG : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (K : ℝ) (hK : 0 ≤ K) (prej : ℕ → Ω → ℝ≥0∞)
    (hbound : ∀ m ω, 0 < ‖gridValues (What m ω) (grid m ω)‖ → prej m ω ≤
      ENNReal.ofReal (K / (r m * (‖gridValues (What m ω) (grid m ω)‖ / Real.sqrt (N m)) ^ 2)))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < prej m ω}) atTop (𝓝 0) := by
  have hdiv := primary_grid_statistic_diverges P N What Wstar mfun tn grid index c hc
    hP1 hP2 hP3 hG
  have hset : ∀ m, {ω | ‖gridValues (What m ω) (grid m ω)‖ / Real.sqrt (N m) < c / 2} =
      {ω | ‖gridValues (What m ω) (grid m ω)‖ < (c/2) * Real.sqrt (N m)} := by
    intro m
    have hs : 0 < Real.sqrt (N m) := Real.sqrt_pos.mpr (by exact_mod_cast hN m)
    ext ω
    simp only [Set.mem_ofPred_eq, div_lt_iff₀ hs]
  refine consistency_of_bound P r hr K (c / 2) hK (by positivity)
    (fun m ω ↦ ‖gridValues (What m ω) (grid m ω)‖ / Real.sqrt (N m)) prej ?_
    (by simpa only [hset] using hdiv) ε hε
  intro m ω hτ
  have hs : 0 < Real.sqrt (N m) := Real.sqrt_pos.mpr (by exact_mod_cast hN m)
  have hpos : 0 < ‖gridValues (What m ω) (grid m ω)‖ := by
    have : 0 < ‖gridValues (What m ω) (grid m ω)‖ / Real.sqrt (N m) :=
      lt_of_lt_of_le (by positivity) hτ
    exact (div_pos_iff_of_pos_right hs).mp this
  exact hbound m ω hpos

end Grid

/-! ### The Lipschitz constant of the quintic weight (sufficient condition for (P1-G)) -/

section Quintic

/-- `|p'(z)| ≤ 15/8` for the derivative of the quintic transition
`p(z) = 1 − 10z³ + 15z⁴ − 6z⁵` on `[0,1]` (zero outside). -/
theorem baseFirst_abs_le (z : ℝ) : |QuinticSmoothing.baseFirst z| ≤ 15 / 8 := by
  simp only [QuinticSmoothing.baseFirst, SmoothSplice.splice]
  split_ifs with h0 h1
  · norm_num
  · have hf : QuinticSmoothing.first z = -30 * (z * (1 - z)) ^ 2 := by
      unfold QuinticSmoothing.first; ring
    rw [hf]
    have hw0 : 0 ≤ z * (1 - z) := mul_nonneg (by linarith) (by linarith)
    have hw1 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    rw [abs_mul, abs_of_neg (by norm_num : (-30:ℝ) < 0), abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · norm_num

/-- The derivative of the quintic weight `σ_λ(x) = base(λx)`. -/
theorem quintic_hasDerivAt (lam x : ℝ) :
    HasDerivAt (QuinticSmoothing.sigma lam) (lam * QuinticSmoothing.baseFirst (lam * x)) x := by
  have h := (QuinticSmoothing.base_hasDerivAt (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
  simp only [mul_one] at h
  have h' : HasDerivAt (QuinticSmoothing.sigma lam) (QuinticSmoothing.baseFirst (lam * x) * lam) x :=
    h
  exact h'.congr_deriv (by ring)

/-- On `(0, 1/λ)` the derivative of `σ_λ` is `−30λ(λx)²(1 − λx)²`. -/
theorem quintic_deriv_formula (lam : ℝ) (hlam : 0 < lam) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / lam) :
    HasDerivAt (QuinticSmoothing.sigma lam) (-30 * lam * (lam * x) ^ 2 * (1 - lam * x) ^ 2) x := by
  have h0 : 0 < lam * x := mul_pos hlam hx0
  have h1 : lam * x < 1 := by
    rw [lt_div_iff₀ hlam] at hx1
    linarith
  refine (quintic_hasDerivAt lam x).congr_deriv ?_
  simp only [QuinticSmoothing.baseFirst, SmoothSplice.splice, QuinticSmoothing.first]
  split_ifs with ha hb
  · exact absurd ha (not_le.mpr h0)
  · ring
  · exact absurd h1.le hb

/-- **The quintic weight is Lipschitz with constant `15λ/8`.** -/
theorem quintic_lipschitz (lam : ℝ) (hlam : 0 < lam) (x y : ℝ) :
    |QuinticSmoothing.sigma lam x - QuinticSmoothing.sigma lam y| ≤ 15 / 8 * lam * |x - y| := by
  have hb : ∀ z ∈ (Set.univ : Set ℝ), ‖lam * QuinticSmoothing.baseFirst (lam * z)‖ ≤ 15 / 8 * lam := by
    intro z _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
    nlinarith [baseFirst_abs_le (lam * z)]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := QuinticSmoothing.sigma lam)
    (fun z _ ↦ (quintic_hasDerivAt lam z).hasDerivWithinAt) hb convex_univ (Set.mem_univ y)
    (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- **The visibility bound of (P1-G) for the quintic weight** (the display in
the discussion of (P1-G)): `|Σ_i {σ_λ(y_i − g) − σ_λ(y_i − t)} e_i| ≤
(15λ/8) |g − t| Σ_i |e_i|`, from `FittedGridConsistency.lipschitz_visibility`. -/
theorem quintic_visibility (lam : ℝ) (hlam : 0 < lam) {N : ℕ} (y e : Fin N → ℝ) (g t : ℝ) :
    |∑ i, (QuinticSmoothing.sigma lam (y i - g) - QuinticSmoothing.sigma lam (y i - t)) * e i| ≤
      15 / 8 * lam * |g - t| * ∑ i, |e i| :=
  FittedGridConsistency.lipschitz_visibility _ _ (quintic_lipschitz lam hlam) y e g t

end Quintic

/-! ### (P1-G) from a Lipschitz weight, and the ML/REML variance condition -/

section Sufficient

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `o_p(1) · O_p(1) = o_p(1)` for nonnegative sequences, in the form used for
(P1-G). -/
theorem tendsto_mul_of_bounded (P : Measure Ω) (Xs S : ℕ → Ω → ℝ) (hX0 : ∀ m ω, 0 ≤ Xs m ω)
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ε < Xs m ω}) atTop (𝓝 0))
    (hS : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ m in atTop, P {ω | M < S m ω} ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ε < Xs m ω * S m ω}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨M, hM, hev⟩ := hS (δ / 2) hδ2
  have h2 := (ENNReal.tendsto_nhds_zero.mp (hX (ε / M) (div_pos hε hM))) (δ / 2) hδ2
  filter_upwards [hev, h2] with m hm1 hm2
  calc P {ω | ε < Xs m ω * S m ω}
      ≤ P ({ω | M < S m ω} ∪ {ω | ε / M < Xs m ω}) := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hcon
        push Not at hcon
        have h1 : Xs m ω * S m ω ≤ ε / M * M :=
          mul_le_mul hcon.2 hcon.1 (by
            by_contra hneg
            push Not at hneg
            have : Xs m ω * S m ω ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (hX0 m ω) hneg.le
            linarith) (div_nonneg hε.le hM.le)
        rw [div_mul_cancel₀ ε hM.ne'] at h1
        linarith
    _ ≤ P {ω | M < S m ω} + P {ω | ε / M < Xs m ω} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hm1 hm2
    _ = δ := ENNReal.add_halves δ

/-- **The sufficient condition for (P1-G) at a finite scale** (discussion of
(P1-G)): for the quintic weight at a scale `λ > 0` that may depend on the data
(a fitted relative scale), if some grid points `g_n` satisfy
`λ|g_n − t_n| → 0` in probability and the fitted marks satisfy
`n⁻¹ Σ_i |ê_i| = O_p(1)`, then
`n^{-1/2}|Ŵ(g_n) − Ŵ(t_n)| = n⁻¹ |Σ_i {σ_λ(ŷ_i − g_n) − σ_λ(ŷ_i − t_n)} ê_i| → 0`
in probability (through `quintic_visibility`). -/
theorem p1g_of_quintic (P : Measure Ω) (N : ℕ → ℕ) (lam : ℕ → Ω → ℝ)
    (hlam : ∀ m ω, 0 < lam m ω) (y e : (m : ℕ) → Ω → Fin (N m) → ℝ) (g t : ℕ → Ω → ℝ)
    (hgt : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ε < lam m ω * |g m ω - t m ω|})
      atTop (𝓝 0))
    (he : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ m in atTop,
      P {ω | M < (∑ i, |e m ω i|) / N m} ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ε < |∑ i, (QuinticSmoothing.sigma (lam m ω) (y m ω i - g m ω) -
      QuinticSmoothing.sigma (lam m ω) (y m ω i - t m ω)) * e m ω i| / N m}) atTop (𝓝 0) := by
  have hX : ∀ ε' : ℝ, 0 < ε' → Tendsto (fun m ↦ P {ω | ε' <
      15 / 8 * (lam m ω * |g m ω - t m ω|)}) atTop (𝓝 0) := by
    intro ε' hε'
    have h := hgt (ε' / (15 / 8)) (by positivity)
    refine h.congr (fun m ↦ ?_)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_lt_iff₀ (by norm_num), mul_comm]
  have hmain := tendsto_mul_of_bounded P (fun m ω ↦ 15 / 8 * (lam m ω * |g m ω - t m ω|))
    (fun m ω ↦ (∑ i, |e m ω i|) / N m)
    (fun m ω ↦ by have := (hlam m ω).le; positivity) hX he ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
    (fun _ ↦ bot_le) (fun m ↦ measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_le hω ?_
  have hv := quintic_visibility (lam m ω) (hlam m ω) (y m ω) (e m ω) (g m ω) (t m ω)
  rw [mul_div_assoc', ← mul_assoc]
  exact div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)

/-- **The variance condition of Theorem `thm:consistency-main` for ML and
REML fits**: if `σ̂² = ν⁻¹ (y − Xβ)ᵀ V⁻¹ (y − Xβ)` with `V = I + Z G Zᵀ`, `G`
positive semidefinite, any coefficient `β` and `0 < ν ≤ n` (`ν = n` for ML,
`ν = n − p` for REML), then `σ̂² ≥ ‖R y‖²/n`, the hypothesis `hσy` of
`power_bound_ks`, `power_bound_finite`, `power_bound_sup` and `power_bound_rms`
(`profiled_variance_ge`). -/
theorem profiled_sigma_ge (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (hG : G.PosSemidef) (β : p → ℝ) (y : ι → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hνn : ν ≤ Fintype.card ι) (σ : ℝ)
    (hσ : σ ^ 2 = ((y - X *ᵥ β) ⬝ᵥ ((ProjectedLikelihood.covariance Z G 1)⁻¹ *ᵥ (y - X *ᵥ β))) / ν) :
    ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2 := by
  rw [hσ, EuclideanSpace.real_norm_sq_eq]
  exact profiled_variance_ge Z X G hG β y ν hν hνn

end Sufficient

section Transfer

open BoundedProcesses

variable {Ω I : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
theorem visibility_sub_le (A B : BoundedPath I) (g t : I) :
    |A g - A t| ≤ |B g - B t| + 2 * ‖A - B‖ := by
  have h1 : |(A - B) g| ≤ ‖A - B‖ := Consistency.abs_apply_le_norm _ _
  have h2 : |(A - B) t| ≤ ‖A - B‖ := Consistency.abs_apply_le_norm _ _
  simp only [lp.coeFn_sub, Pi.sub_apply] at h1 h2
  have := abs_sub_abs_le_abs_sub (A g - A t) (B g - B t)
  have h3 : |A g - A t - (B g - B t)| ≤ |A g - B g| + |A t - B t| := by
    rw [show A g - A t - (B g - B t) = (A g - B g) - (A t - B t) by ring]
    exact abs_sub _ _
  linarith

/-- One direction of the transfer of (P1-G) along (P3). -/
theorem p1g_transfer_of (P : Measure Ω) (N : ℕ → ℕ) (A B : ℕ → Ω → BoundedPath I)
    (g t : ℕ → Ω → I)
    (hAB : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ε < ‖A m ω - B m ω‖ / Real.sqrt (N m)})
      atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |B m ω (g m ω) - B m ω (t m ω)| / Real.sqrt (N m)}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ε < |A m ω (g m ω) - A m ω (t m ω)| / Real.sqrt (N m)})
      atTop (𝓝 0) := by
  refine SecondaryIndicator.transfer_off_bad P _
    (fun m ↦ {ω | ε / 2 < |B m ω (g m ω) - B m ω (t m ω)| / Real.sqrt (N m)})
    (fun m ↦ {ω | ε / 4 < ‖A m ω - B m ω‖ / Real.sqrt (N m)}) (fun m ω hω ↦ ?_)
    (hB (ε / 2) (by positivity)) (hAB (ε / 4) (by positivity))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hle := visibility_sub_le (A m ω) (B m ω) (g m ω) (t m ω)
  have hs := Real.sqrt_nonneg (N m : ℝ)
  have hdiv : |A m ω (g m ω) - A m ω (t m ω)| / Real.sqrt (N m) ≤
      |B m ω (g m ω) - B m ω (t m ω)| / Real.sqrt (N m) +
        2 * (‖A m ω - B m ω‖ / Real.sqrt (N m)) := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right hle hs
  linarith [hcon.1, hcon.2]

/-- **Given (P3), (P1-G) for the fitted path is equivalent to the same
condition for the pseudo-true path `W*`** (discussion of (P1-G)). -/
theorem p1g_transfer (P : Measure Ω) (N : ℕ → ℕ) (What Wstar : ℕ → Ω → BoundedPath I)
    (g t : ℕ → Ω → I)
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω - Wstar m ω‖ / Real.sqrt (N m)}) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (g m ω) - What m ω (t m ω)| / Real.sqrt (N m)}) atTop (𝓝 0)) ↔
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (g m ω) - Wstar m ω (t m ω)| / Real.sqrt (N m)}) atTop (𝓝 0)) := by
  constructor
  · intro h ε hε
    refine p1g_transfer_of P N Wstar What g t (fun ε' hε' ↦ ?_) h ε hε
    simpa only [norm_sub_rev] using hP3 ε' hε'
  · intro h ε hε
    exact p1g_transfer_of P N What Wstar g t hP3 h ε hε

end Transfer

end EP

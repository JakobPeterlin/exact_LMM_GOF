import ResidualProcesses.Consistency
import ResidualProcesses.ScaleRankLaw
import ResidualProcesses.ProjectedLikelihood

/-! **Theorem `thm:exact-power` and Corollary `cor:exact-consistency`**
(supplement, Section "A finite-sample power bound for the exact tests"), and
main-text Theorem `thm:consistency-main`.

Everything here is deterministic given the data, or a statement about the
Monte Carlo draws only.  A statistic is a seminorm `T` on mark vectors (the
path map `m ↦ w_m` is linear, so `m ↦ T(w_m)` is a seminorm whenever `T` is a
seminorm on paths); the primary statistic is `T(c + z₀)`, the secondary ones
`T(c + z_b)`, the offset statistic `T(c)`, and `Δ = T(c + z₀) − T(c)`.

* `gap_le_of_reach`: the triangle-inequality step of (i);
* `single_reach_le`, `reach_union_le`, `exact_power_i`: Markov's inequality
  for one draw from the second-moment bound `E T(z_b)² ≤ M` (the input of
  Lemma `lem:exact-secondary-moment`, with `M = C_T d²`) and the union bound
  over the `B` draws, for the Monte Carlo `p`-value `Consistency.mcPValue`;
* `profiled_variance_ge`, `radius_sq_le`, `exact_power_ii`: part (ii), from
  the likelihood split `ProjectedLikelihood.residual_quadratic_decomposition`;
* `minp_rank_le`, `minp_pvalue_le`, `exact_power_iii`: part (iii), the
  counting argument for the symmetric minimum-`p` rule `ScaleRankLaw.pvalue`;
* `consistency_of_rate` (the condition `r τ² → ∞` in probability of
  Theorem `thm:consistency-main`), `consistency_of_bound`, `unconditional_bound`,
  `exact_consistency_ks`:
  Corollary `cor:exact-consistency`, case (a) through
  `Consistency.primary_statistic_diverges`, case (c) as `consistency_of_bound`
  with the offset condition as hypothesis.  The root-CvM case (b) is
  `exact_consistency_rootCvm` in module `EPRootCvm`; the composition with the
  moment lemma for the actual draws is in module `EPAssembly`. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace EP

open ResidualProcesses

/-! ### Part (i): triangle inequality, Markov and union bounds -/

section PartOne

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The triangle inequality: a secondary statistic `T(c + z)` reaches the
primary one `T(c + z₀)` only if `T(z) ≥ T(c + z₀) − T(c)`. -/
theorem gap_le_of_reach (T : Seminorm ℝ E) (c z₀ z : E) (h : T (c + z₀) ≤ T (c + z)) :
    T (c + z₀) - T c ≤ T z := by
  have := map_add_le_add T c z
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Markov's inequality for one draw: if `E T(z)² ≤ M` and `Δ > 0`, then
`P(T(c + z) ≥ T(c + z₀)) ≤ M/Δ²`. -/
theorem single_reach_le (P : Measure Ω) (T : Seminorm ℝ E) (c z₀ : E) (z : Ω → E)
    (hm : AEMeasurable (fun ω ↦ T (z ω)) P) (M : ℝ)
    (hM : ∫⁻ ω, ENNReal.ofReal (T (z ω) ^ 2) ∂P ≤ ENNReal.ofReal M)
    (hΔ : 0 < T (c + z₀) - T c) :
    P {ω | T (c + z₀) ≤ T (c + z ω)} ≤
      ENNReal.ofReal M / ENNReal.ofReal ((T (c + z₀) - T c) ^ 2) := by
  set Δ := T (c + z₀) - T c with hΔdef
  have hsub : {ω | T (c + z₀) ≤ T (c + z ω)} ⊆
      {ω | ENNReal.ofReal (Δ ^ 2) ≤ ENNReal.ofReal (T (z ω) ^ 2)} := by
    intro ω hω
    have h1 := gap_le_of_reach T c z₀ (z ω) hω
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hf : AEMeasurable (fun ω ↦ ENNReal.ofReal (T (z ω) ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hm.pow_const 2)
  calc P {ω | T (c + z₀) ≤ T (c + z ω)}
      ≤ P {ω | ENNReal.ofReal (Δ ^ 2) ≤ ENNReal.ofReal (T (z ω) ^ 2)} := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (T (z ω) ^ 2) ∂P) / ENNReal.ofReal (Δ ^ 2) :=
        meas_ge_le_lintegral_div hf (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M / ENNReal.ofReal (Δ ^ 2) := by gcongr

/-- The union bound over the `B` draws. -/
theorem reach_union_le (P : Measure Ω) (T : Seminorm ℝ E) (c z₀ : E) (B : ℕ)
    (z : Fin B → Ω → E) (hm : ∀ b, AEMeasurable (fun ω ↦ T (z b ω)) P) (M : ℝ)
    (hM : ∀ b, ∫⁻ ω, ENNReal.ofReal (T (z b ω) ^ 2) ∂P ≤ ENNReal.ofReal M)
    (hΔ : 0 < T (c + z₀) - T c) :
    P {ω | ∃ b, T (c + z₀) ≤ T (c + z b ω)} ≤
      B * (ENNReal.ofReal M / ENNReal.ofReal ((T (c + z₀) - T c) ^ 2)) := by
  calc P {ω | ∃ b, T (c + z₀) ≤ T (c + z b ω)}
      = P (⋃ b, {ω | T (c + z₀) ≤ T (c + z b ω)}) := by
        congr 1
        ext ω
        simp
    _ ≤ ∑ b, P {ω | T (c + z₀) ≤ T (c + z b ω)} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _b : Fin B, (ENNReal.ofReal M / ENNReal.ofReal ((T (c + z₀) - T c) ^ 2)) :=
        Finset.sum_le_sum (fun b _ ↦ single_reach_le P T c z₀ (z b) (hm b) M (hM b) hΔ)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The Monte Carlo `p`-value exceeds `1/(B+1)` only if some secondary
statistic reaches the primary one. -/
theorem reach_of_pvalue_gt {Ξ : Type*} (B : ℕ) (T₀ : ℝ) (S : Ξ → ℝ) (ξs : Fin B → Ξ)
    (h : 1 / ((B:ℝ) + 1) < Consistency.mcPValue B T₀ S ξs) : ∃ b, T₀ ≤ S (ξs b) := by
  by_contra hcon
  push Not at hcon
  have hα : 1 ≤ 1 / ((B:ℝ) + 1) * ((B:ℝ) + 1) := by
    rw [one_div, inv_mul_cancel₀ (by positivity)]
  exact absurd (Consistency.mcPValue_le_of_none B T₀ S ξs _ hα hcon) (not_le.mpr h)

/-- **Theorem `thm:exact-power` (i).**  For every draw
`P(T_b ≥ T₀) ≤ M/Δ²`, and `P(p̂ > 1/(B+1)) ≤ B M/Δ²`, where `M` bounds the
second moment `E T(z_b)²` of every secondary statistic beyond the offset
(`M = C_T d²` by Lemma `lem:exact-secondary-moment`). -/
theorem exact_power_i (P : Measure Ω) (T : Seminorm ℝ E) (c z₀ : E) (B : ℕ)
    (z : Fin B → Ω → E) (hm : ∀ b, AEMeasurable (fun ω ↦ T (z b ω)) P) (M : ℝ)
    (hM : ∀ b, ∫⁻ ω, ENNReal.ofReal (T (z b ω) ^ 2) ∂P ≤ ENNReal.ofReal M)
    (hΔ : 0 < T (c + z₀) - T c) :
    (∀ b, P {ω | T (c + z₀) ≤ T (c + z b ω)} ≤
        ENNReal.ofReal M / ENNReal.ofReal ((T (c + z₀) - T c) ^ 2)) ∧
      P {ω | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B (T (c + z₀)) (fun x ↦ T (c + x)) (fun b ↦ z b ω)} ≤
        B * (ENNReal.ofReal M / ENNReal.ofReal ((T (c + z₀) - T c) ^ 2)) := by
  refine ⟨fun b ↦ single_reach_le P T c z₀ (z b) (hm b) M (hM b) hΔ, ?_⟩
  refine le_trans (measure_mono ?_) (reach_union_le P T c z₀ B z hm M hM hΔ)
  intro ω hω
  exact reach_of_pvalue_gt B _ _ _ hω

end PartOne

/-! ### Part (ii): `d² ≤ n/r` and the rate form of the bound -/

section PartTwo

open Matrix

/-- `d² = ‖R y‖²/(σ̂² r) ≤ n/r` as soon as `σ̂² ≥ ‖R y‖²/n`. -/
theorem radius_sq_le (a σ2 r n : ℝ) (hσ : 0 < σ2) (hr : 0 < r) (hn : 0 < n)
    (h : a / n ≤ σ2) : a / (σ2 * r) ≤ n / r := by
  have h' : a ≤ n * σ2 := by
    rw [div_le_iff₀ hn] at h
    linarith
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- **The profiled error variance is at least `‖R y‖²/n`**: by the likelihood
split `(y − Xβ)ᵀ V⁻¹ (y − Xβ) = ‖R y‖² + (Π(y − Xβ))ᵀ V⁻¹ Π(y − Xβ)` with
`V = I + Z G Zᵀ` (`G` the relative random-effect covariance), at any
coefficient `β` (in particular at `β̂`) and for any divisor `0 < ν ≤ n`
(`ν = n` for ML, `ν = n − p` for REML). -/
theorem profiled_variance_ge (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (hG : G.PosSemidef) (β : p → ℝ) (y : ι → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hνn : ν ≤ Fintype.card ι) :
    PredictionMatrices.sqNorm (ProjectedLikelihood.noiseProjection Z X *ᵥ y) /
        Fintype.card ι ≤
      ((y - X *ᵥ β) ⬝ᵥ ((ProjectedLikelihood.covariance Z G 1)⁻¹ *ᵥ (y - X *ᵥ β))) / ν := by
  have hdec := ProjectedLikelihood.residual_quadratic_decomposition Z X G 1 hG one_pos β y
  have hnn := ProjectedLikelihood.structured_quadratic_nonneg Z X
    (ProjectedLikelihood.covariance Z G 1) (ProjectedLikelihood.covariance_posDef Z G 1 hG one_pos)
    β y
  unfold ProjectedLikelihood.structuredQuadratic at hnn
  rw [hdec, div_one]
  have hs : 0 ≤ PredictionMatrices.sqNorm (ProjectedLikelihood.noiseProjection Z X *ᵥ y) := by
    unfold PredictionMatrices.sqNorm
    exact Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  have hn : (0:ℝ) < Fintype.card ι := lt_of_lt_of_le hν hνn
  calc PredictionMatrices.sqNorm (ProjectedLikelihood.noiseProjection Z X *ᵥ y) / Fintype.card ι
      ≤ PredictionMatrices.sqNorm (ProjectedLikelihood.noiseProjection Z X *ᵥ y) / ν :=
        div_le_div_of_nonneg_left hs hν hνn
    _ ≤ _ := by gcongr; linarith

/-- The rate form: `B C d²/Δ² ≤ B C/(r τ²)` with `τ = Δ/√n`, when `d² ≤ n/r`. -/
theorem rate_le (B C d2 Δ r n : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hΔ : 0 < Δ) (hr : 0 < r)
    (hn : 0 < n) (hd : d2 ≤ n / r) :
    B * (C * d2) / Δ ^ 2 ≤ B * C / (r * (Δ / Real.sqrt n) ^ 2) := by
  have heq : B * C / (r * (Δ / Real.sqrt n) ^ 2) = B * (C * (n / r)) / Δ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn.le]
    field_simp
  rw [heq]
  gcongr

end PartTwo

section PartTwoProb

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem `thm:exact-power` (ii).**  If the second moments are at most
`C_T d²` and `d² ≤ n/r` (which holds when `σ̂² ≥ ‖R y‖²/n`, `radius_sq_le`,
in particular for ML and REML fits, `profiled_variance_ge`), then
`P(p̂ > 1/(B+1)) ≤ B C_T/(r τ²)` with `τ = Δ/√n`. -/
theorem exact_power_ii (P : Measure Ω) (T : Seminorm ℝ E) (c z₀ : E) (B : ℕ)
    (z : Fin B → Ω → E) (hm : ∀ b, AEMeasurable (fun ω ↦ T (z b ω)) P) (C d2 r n : ℝ)
    (hC : 0 ≤ C) (hr : 0 < r) (hn : 0 < n) (hd : d2 ≤ n / r)
    (hM : ∀ b, ∫⁻ ω, ENNReal.ofReal (T (z b ω) ^ 2) ∂P ≤ ENNReal.ofReal (C * d2))
    (hΔ : 0 < T (c + z₀) - T c) :
    P {ω | 1 / ((B:ℝ) + 1) <
        Consistency.mcPValue B (T (c + z₀)) (fun x ↦ T (c + x)) (fun b ↦ z b ω)} ≤
      ENNReal.ofReal (B * C / (r * ((T (c + z₀) - T c) / Real.sqrt n) ^ 2)) := by
  refine (exact_power_i P T c z₀ B z hm (C * d2) hM hΔ).2.trans ?_
  set Δ := T (c + z₀) - T c
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  rw [← ENNReal.ofReal_div_of_pos hΔ2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg B), ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (rate_le B C d2 Δ r n (Nat.cast_nonneg B) hC hΔ hr hn hd)

end PartTwoProb

/-! ### Part (iii): the minimum-`p` rule -/

section PartThree

open DataDrivenRanks FiniteRankCalibration

variable {J : Type*} [Fintype J] [Nonempty J]

omit [Fintype J] [Nonempty J] in
/-- A row whose marginal rank in column `j` is at most one is the strict
maximum of that column. -/
theorem eq_of_rank_le_one {R : Type*} [Fintype R] (A : R → J → ℝ) (j : J) (b b' : R)
    (h : rank (fun b ↦ -A b j) b ≤ 1) (h' : A b j ≤ A b' j) : b' = b := by
  classical
  have hmem : ∀ x ∈ ({b, b'} : Finset R), x ∈ univ.filter (fun x ↦ -A x j ≤ -A b j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
  have hcard := Finset.card_le_card (fun x hx ↦ hmem x hx)
  have hle : (univ.filter (fun x ↦ -A x j ≤ -A b j)).card ≤ 1 := h
  by_contra hne
  have : ({b, b'} : Finset R).card = 2 := Finset.card_pair (Ne.symm hne)
  omega

/-- **The counting argument of part (iii).**  If in some column `j₀` the
primary statistic strictly exceeds all `B` secondary statistics, then the
primary row has rank at most `|J|` under the minimum-`p` rule: each counted
row is the strict maximum of some column, and a column has at most one strict
maximum. -/
theorem minp_rank_le (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ) (j₀ : J)
    (hstrict : ∀ b, v b j₀ < x j₀) :
    rank (scaleScore (ScaleRankStability.array B x v)) 0 ≤ Fintype.card J := by
  classical
  set A := ScaleRankStability.array B x v with hA
  -- the primary row has marginal rank one in column `j₀`
  have h0 : rank (fun b ↦ -A b j₀) 0 ≤ 1 := by
    unfold rank
    apply Finset.card_le_one.mpr
    have hz : ∀ a ∈ univ.filter (fun b' ↦ -A b' j₀ ≤ -A 0 j₀), a = 0 := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine Fin.cases (fun _ ↦ rfl) (fun b hb ↦ ?_) a ha
      exfalso
      have h1 : A (Fin.succ b) j₀ = v b j₀ := rfl
      have h2 : A 0 j₀ = x j₀ := rfl
      have := hstrict b
      linarith
    intro a ha a' ha'
    rw [hz a ha, hz a' ha']
  have hM0 : scaleScore A 0 ≤ 1 := by
    unfold scaleScore
    refine (Finset.inf'_le _ (Finset.mem_univ j₀)).trans ?_
    exact_mod_cast h0
  -- each counted row is the strict maximum of a column
  have hcol : ∀ b, scaleScore A b ≤ scaleScore A 0 → ∃ j, rank (fun b' ↦ -A b' j) b ≤ 1 := by
    intro b hb
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset J)) univ_nonempty
      (fun j ↦ (rank (fun b' ↦ -A b' j) b : ℝ))
    refine ⟨j, ?_⟩
    have : (rank (fun b' ↦ -A b' j) b : ℝ) ≤ 1 := by
      have h := hb.trans hM0
      unfold scaleScore at h
      rwa [hj] at h
    exact_mod_cast this
  let f : Fin (B+1) → J := fun b ↦
    if h : ∃ j, rank (fun b' ↦ -A b' j) b ≤ 1 then h.choose else Classical.arbitrary J
  have hf : ∀ b, scaleScore A b ≤ scaleScore A 0 → rank (fun b' ↦ -A b' (f b)) b ≤ 1 := by
    intro b hb
    have h := hcol b hb
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  unfold rank
  calc (univ.filter (fun b' ↦ scaleScore A b' ≤ scaleScore A 0)).card
      ≤ (univ : Finset J).card := by
        apply Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
        intro b hb b' hb' hbb'
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
        have h1 := hf b hb
        have h2 := hf b' hb'
        rw [hbb'] at h1
        rcases le_total (A b (f b')) (A b' (f b')) with hle | hle
        · exact (eq_of_rank_le_one A (f b') b b' h1 hle).symm
        · exact eq_of_rank_le_one A (f b') b' b h2 hle
    _ = Fintype.card J := Finset.card_univ

/-- The minimum-`p` value is at most `|J|/(B+1)` on that event. -/
theorem minp_pvalue_le (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ) (j₀ : J)
    (hstrict : ∀ b, v b j₀ < x j₀) :
    ScaleRankLaw.pvalue B (x, v) ≤ (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) := by
  unfold ScaleRankLaw.pvalue
  gcongr
  exact_mod_cast minp_rank_le B x v j₀ hstrict

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem `thm:exact-power` (iii).**  For the minimum-`p` rule over `J`
columns computed from the same draws, the probability that the rule's
`p`-value exceeds `|J|/(B+1)` is at most, for every column `j`, the
probability that some secondary statistic of column `j` reaches its primary
statistic; hence (by `reach_union_le`, `exact_power_ii`) at most the
smallest of the single-column bounds. -/
theorem exact_power_iii (P : Measure Ω) (B : ℕ) (x : Ω → J → ℝ) (v : Ω → Fin B → J → ℝ)
    (j : J) :
    P {ω | (Fintype.card J : ℝ) / ((B + 1 : ℕ) : ℝ) < ScaleRankLaw.pvalue B (x ω, v ω)} ≤
      P {ω | ∃ b, x ω j ≤ v ω b j} := by
  apply measure_mono
  intro ω hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hcon hω
  exact absurd (minp_pvalue_le B (x ω) (v ω) j hcon) (not_le.mpr hω)

end PartThree

/-! ### Corollary `cor:exact-consistency` -/

section Corollary

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Consistency from the power bound.**  If, for every data set with
`τ ≥ δ`, the conditional probability `prej` of `{p̂ > 1/(B+1)}` given the
data is at most `K/(r τ²)` (Theorem `thm:exact-power` (ii) with
`K = B C_T`), if `r → ∞`, and if `τ ≥ δ > 0` with probability tending to one,
then `prej → 0` in probability. -/
theorem consistency_of_bound (P : Measure Ω) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (τ : ℕ → Ω → ℝ) (prej : ℕ → Ω → ℝ≥0∞)
    (hbound : ∀ m ω, δ ≤ τ m ω → prej m ω ≤ ENNReal.ofReal (K / (r m * τ m ω ^ 2)))
    (hτ : Tendsto (fun m ↦ P {ω | τ m ω < δ}) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < prej m ω}) atTop (𝓝 0) := by
  have hev : ∀ᶠ m in atTop, K / (ε * δ ^ 2) + 1 ≤ r m := hr.eventually_ge_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hτ
    (Eventually.of_forall (fun _ ↦ bot_le)) ?_
  filter_upwards [hev] with m hm
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hrpos : 0 < r m := lt_of_lt_of_le (by positivity) hm
  have h1 := hbound m ω hcon
  have hτpos : 0 < τ m ω := lt_of_lt_of_le hδ hcon
  have h2 : K / (r m * τ m ω ^ 2) ≤ K / (r m * δ ^ 2) := by
    apply div_le_div_of_nonneg_left hK (by positivity)
    gcongr
  have h3 : K / (r m * δ ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have : K / (ε * δ ^ 2) < r m := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  have : prej m ω ≤ ENNReal.ofReal ε :=
    h1.trans (ENNReal.ofReal_le_ofReal (h2.trans h3.le))
  exact absurd hω (not_lt.mpr this)

/-- **The general rate condition of Theorem `thm:consistency-main`**: if the
conditional probability `prej` of `{p̂ > 1/(B+1)}` is at most `K/ρ` whenever
`ρ = r τ² > 0` (Theorem `thm:exact-power` (ii)), and `ρ → ∞` in probability,
then `prej → 0` in probability. -/
theorem consistency_of_rate (P : Measure Ω) (K : ℝ) (hK : 0 ≤ K) (ρ : ℕ → Ω → ℝ)
    (prej : ℕ → Ω → ℝ≥0∞) (hbound : ∀ m ω, 0 < ρ m ω → prej m ω ≤ ENNReal.ofReal (K / ρ m ω))
    (hρ : ∀ M : ℝ, Tendsto (fun m ↦ P {ω | ρ m ω < M}) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < prej m ω}) atTop (𝓝 0) := by
  set M := K / ε + 1 with hM
  have hMpos : 0 < M := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hρ M)
    (fun _ ↦ bot_le) (fun m ↦ measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ρ m ω := lt_of_lt_of_le hMpos hcon
  have h1 : K / ρ m ω ≤ K / M := div_le_div_of_nonneg_left hK hMpos hcon
  have h2 : K / M < ε := by
    rw [div_lt_iff₀ hMpos, hM]
    have : K = K / ε * ε := by field_simp
    nlinarith
  exact absurd hω (not_lt.mpr ((hbound m ω hpos).trans
    (ENNReal.ofReal_le_ofReal (h1.trans h2.le))))

/-- **The `B C_T/(r δ²) + o(1)` form.**  If the conditional rejection
probability is at most one, and at most `K/(r δ²)` on `{τ ≥ δ}`, then the
unconditional probability `∫ prej dP` is at most `K/(r δ²) + P(τ < δ)`. -/
theorem unconditional_bound (P : Measure Ω) [IsProbabilityMeasure P] (K r δ : ℝ)
    (τ : Ω → ℝ) (hτm : Measurable τ) (prej : Ω → ℝ≥0∞) (hle1 : ∀ ω, prej ω ≤ 1)
    (hbound : ∀ ω, δ ≤ τ ω → prej ω ≤ ENNReal.ofReal (K / (r * δ ^ 2))) :
    ∫⁻ ω, prej ω ∂P ≤ ENNReal.ofReal (K / (r * δ ^ 2)) + P {ω | τ ω < δ} := by
  have hmeas : MeasurableSet {ω | τ ω < δ} := measurableSet_lt hτm measurable_const
  calc ∫⁻ ω, prej ω ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (K / (r * δ ^ 2)) + {ω | τ ω < δ}.indicator 1 ω) ∂P := by
        apply lintegral_mono
        intro ω
        by_cases h : τ ω < δ
        · simp only [Set.indicator_of_mem (show ω ∈ {ω | τ ω < δ} from h), Pi.one_apply]
          exact (hle1 ω).trans le_add_self
        · exact (hbound ω (not_lt.mp h)).trans le_self_add
    _ = ENNReal.ofReal (K / (r * δ ^ 2)) + P {ω | τ ω < δ} := by
        rw [lintegral_add_right _ (measurable_one.indicator hmeas), lintegral_const,
          measure_univ, mul_one, lintegral_indicator_one hmeas]

/-- **Corollary `cor:exact-consistency` (a), KS statistic.**  Under
(P1)–(P3) for an `O`-type process (offset zero, `τ = ‖Ŵ‖/√n`), the
growth of the primary statistic `Consistency.primary_statistic_diverges` and
the power bound give: the conditional probability of `{p̂ > 1/(B+1)}` tends
to zero in probability whenever `r → ∞`; for `α(B+1) ≥ 1` this contains
`{p̂ > α}`. -/
theorem exact_consistency_ks {I : Type*} (P : Measure Ω) (N : ℕ → ℕ) (hN : ∀ m, 0 < N m)
    (What Wstar : ℕ → Ω → BoundedProcesses.BoundedPath I) (mfun : ℕ → Ω → I → ℝ)
    (tn : ℕ → Ω → I) (c : ℝ) (hc : 0 < c)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (K : ℝ) (hK : 0 ≤ K) (prej : ℕ → Ω → ℝ≥0∞)
    (hbound : ∀ m ω, 0 < ‖What m ω‖ → prej m ω ≤
      ENNReal.ofReal (K / (r m * (‖What m ω‖ / Real.sqrt (N m)) ^ 2)))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε < prej m ω}) atTop (𝓝 0) := by
  have hdiv := Consistency.primary_statistic_diverges P N What Wstar mfun tn c hc hP1 hP2 hP3
  have hset : ∀ m, {ω | ‖What m ω‖ / Real.sqrt (N m) < c / 2} =
      {ω | ‖What m ω‖ < (c/2) * Real.sqrt (N m)} := by
    intro m
    have hs : 0 < Real.sqrt (N m) := Real.sqrt_pos.mpr (by exact_mod_cast hN m)
    ext ω
    simp only [Set.mem_ofPred_eq, div_lt_iff₀ hs]
  refine consistency_of_bound P r hr K (c / 2) hK (by positivity)
    (fun m ω ↦ ‖What m ω‖ / Real.sqrt (N m)) prej ?_ (by simpa only [hset] using hdiv) ε hε
  intro m ω hτ
  have hs : 0 < Real.sqrt (N m) := Real.sqrt_pos.mpr (by exact_mod_cast hN m)
  have hpos : 0 < ‖What m ω‖ := by
    have : 0 < ‖What m ω‖ / Real.sqrt (N m) := lt_of_lt_of_le (by positivity) hτ
    exact (div_pos_iff_of_pos_right hs).mp this
  exact hbound m ω hpos

end Corollary

end EP

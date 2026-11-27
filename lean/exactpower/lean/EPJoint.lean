import ResidualProcesses.ExactConditionalCalibration
import ResidualProcesses.WeakRankCalibration

/-! **Corollary `cor:joint-main`** (joint calibration across processes and
scales), as an instance of the exact calibration theorem
`ExactConditionalCalibration.exact_conditional_calibration_general`.

The columns `c : C` form any finite, prespecified family; column `c` uses
the fitted mark vector of process `proc c` (one of the diagnostics `a`, with
its fitted offset) and any measurable statistic `stat c` of the summaries
`q = (Πy, ‖Ry‖²)` and that mark vector (orderings, weights, scales and grids
enter through `q`, so they are `H`-measurable).  Every column of a row uses
the same projected direction.  The joint minimum-`p` rule
`ScaleRankLaw.pvalue` over the `|C|` columns then has conditional size at
most `⌊α(B+1)⌋/(B+1)` given the summaries, for the reference kernel and for
the implemented experiment with independent Gaussian draws, and the actual
column vector has that reference kernel as its conditional law
(`joint_calibration`).  When the `B + 1` statistics of each column are almost
surely pairwise distinct, the lower bound of Proposition
`prop:finite-rank-main` holds with `J = |C|` columns
(`joint_lower_bound`, from `iid_minp_lower`, an instance of
`WeakRankCalibration.minp_exchangeable` for the independent and identically
distributed rows); `minp_example_B999` is the numerical example after the
proposition (`B = 999`, five columns, level `0.05`: `[0.046, 0.050]`). -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace EP

open ResidualProcesses ExactConditionalCalibration ProjectedLikelihood LikelihoodSummaries
  GaussianSubspaces RandomLMMKernels

variable {Ω ι κ p a C : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [Fintype p]
  [Fintype a] [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [Fintype C] [Nonempty C]

/-- The column statistic vector of the joint test: column `c` evaluates
`stat c` on the summaries and on the marks of process `proc c`. -/
def jointStat (proc : C → a) (stat : C → ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ) :
    ((ι → ℝ) × ℝ) × (a → ι → ℝ) → C → ℝ :=
  fun z c ↦ stat c (z.1, z.2 (proc c))

omit [Fintype ι] [Fintype a] [DecidableEq ι] [Fintype C] [Nonempty C] in
theorem jointStat_measurable (proc : C → a) (stat : C → ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ)
    (hstat : ∀ c, Measurable (stat c)) : Measurable (jointStat proc stat) := by
  apply Measurable.of_eval
  intro c
  exact (hstat c).comp (measurable_fst.prodMk ((measurable_pi_apply (proc c)).comp measurable_snd))

/-- **Corollary `cor:joint-main`.** -/
theorem joint_calibration (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hmA : Measurable A)
    (hA : ∀ q j, A q j * noiseProjection Z X = noiseProjection Z X)
    (proc : C → a) (stat : C → ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ)
    (hstat : ∀ c, Measurable (stat c)) :
    let y := fun ω ↦ X *ᵥ β + Z *ᵥ b ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ jointStat proc stat (Q ω, fun j ↦ (scale (Q ω))⁻¹ • (A (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω, S ω))
    let K := referenceKernel Z X scale hs A hmA (jointStat proc stat)
      (jointStat_measurable proc stat hstat)
    M.IsCondKernel K ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B
          (jointStat proc stat (q, referenceMarks Z X scale A q ξ.1),
          fun b ↦ jointStat proc stat (q, referenceMarks Z X scale A q (ξ.2 b))) ≤ α} ≤
            (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) := by
  intro y Q S M K
  obtain ⟨h1, -, h3, h4, -⟩ := exact_conditional_calibration_general P Z X hR β σ hσ b ε hmb hmε
    hε hbε scale hs A hmA hA (jointStat proc stat) (jointStat_measurable proc stat hstat)
  exact ⟨h1, h3, h4⟩

/-- **The lower bound of Proposition `prop:finite-rank-main` for independent
and identically distributed rows**: if the `B + 1` rows are independent with
common law `ν` of the column vector and the statistics of each column are
almost surely pairwise distinct, the minimum-`p` value satisfies
`P(p̂ ≤ α) ≥ max{0, ⌊α(B+1)⌋ + 1 − |C|}/(B+1)`. -/
theorem iid_minp_lower (ν : Measure (C → ℝ)) [IsProbabilityMeasure ν] (B : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hties : ∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ ν)), ∀ c, Function.Injective (fun b ↦ V b c)) :
    max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
      (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real {z | ScaleRankLaw.pvalue B z ≤ α} := by
  have hex : ∀ σ : Equiv.Perm (Fin (B + 1)),
      (Measure.pi (fun _ : Fin (B + 1) ↦ ν)).map (fun V ↦ V ∘ σ) =
        Measure.pi (fun _ : Fin (B + 1) ↦ ν) :=
    fun σ ↦ FiniteRankCalibration.iid_exchangeable ν σ
  have h := (WeakRankCalibration.minp_exchangeable B (Measure.pi (fun _ : Fin (B + 1) ↦ ν)) hex
    hα0 hα1).2 hties
  refine h.trans (le_of_eq ?_)
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) ↦ ν) 0).hasLaw
  have he := hs.measure_eq (p := fun z : (C → ℝ) × (Fin B → C → ℝ) ↦ ScaleRankLaw.pvalue B z ≤ α)
    (measurableSet_le (ScaleRankLaw.pvalue_measurable B) measurable_const)
  have harr (z : Fin (B + 1) → C → ℝ) :
      ScaleRankStability.array B (z 0) (fun b ↦ z b.succ) = z := by
    funext b
    refine Fin.cases ?_ (fun j ↦ ?_) b <;> rfl
  change (Measure.pi (fun _ : Fin (B + 1) ↦ ν))
    {z | (DataDrivenRanks.rank (FiniteRankCalibration.scaleScore
      (ScaleRankStability.array B (z 0) (fun b ↦ z b.succ))) 0 : ℝ) / (B + 1 : ℕ) ≤ α} = _ at he
  simp only [harr] at he
  simp only [Measure.real]
  rw [he]

omit [Fintype a] in
/-- **Corollary `cor:joint-main`, lower bound under the no-ties condition.**
In the setting of `joint_calibration`, if for the summaries `q` the `B + 1`
statistics of each column are almost surely pairwise distinct under the
reference kernel, the joint minimum-`p` rule has conditional rejection
probability at least `max{0, ⌊α(B+1)⌋ + 1 − |C|}/(B+1)`, for the reference
kernel and for the implemented experiment with independent Gaussian draws. -/
theorem joint_lower_bound
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hmA : Measurable A)
    (proc : C → a) (stat : C → ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ)
    (hstat : ∀ c, Measurable (stat c)) (q : (ι → ℝ) × ℝ) (B : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let K := referenceKernel Z X scale hs A hmA (jointStat proc stat)
      (jointStat_measurable proc stat hstat)
    (∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)), ∀ c, Function.Injective (fun b ↦ V b c)) →
    max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ∧
    max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B
          (jointStat proc stat (q, referenceMarks Z X scale A q ξ.1),
          fun b ↦ jointStat proc stat (q, referenceMarks Z X scale A q (ξ.2 b))) ≤ α} := by
  intro K hties
  have h1 := iid_minp_lower (K q) B hα0 hα1 hties
  refine ⟨h1, ?_⟩
  have hT := jointStat_measurable proc stat hstat
  have hf : Measurable (fun ξ : ι → ℝ ↦ jointStat proc stat (q, referenceMarks Z X scale A q ξ)) :=
    (reference_statistic_measurable Z X scale hs A hmA (jointStat proc stat) hT).comp
      (measurable_const.prodMk measurable_id)
  have hl := ScaleRankLaw.product_draw_law (standardNormalLaw ι) _ _ hf hf B
  rw [hl.measureReal_eq (p := fun z ↦ ScaleRankLaw.pvalue B z ≤ α)
    (measurableSet_le (ScaleRankLaw.pvalue_measurable B) measurable_const),
    ← reference_kernel_apply Z X scale hs A hmA (jointStat proc stat) hT q]
  exact h1

/-- **Corollary `cor:joint-main`, lower bound, unconditional form**: if the
no-ties condition of `joint_lower_bound` holds for almost every value of the
summaries, the unconditional rejection probability of the joint minimum-`p`
rule (actual data, `B` independent reference rows) is at least
`max{0, ⌊α(B+1)⌋ + 1 − |C|}/(B+1)`. -/
theorem joint_lower_unconditional (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hmA : Measurable A)
    (hA : ∀ q j, A q j * noiseProjection Z X = noiseProjection Z X)
    (proc : C → a) (stat : C → ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ)
    (hstat : ∀ c, Measurable (stat c)) (B : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let y := fun ω ↦ X *ᵥ β + Z *ᵥ b ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ jointStat proc stat (Q ω, fun j ↦ (scale (Q ω))⁻¹ • (A (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω, S ω))
    let K := referenceKernel Z X scale hs A hmA (jointStat proc stat)
      (jointStat_measurable proc stat hstat)
    (∀ᵐ q ∂M.fst, ∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
      ∀ c, Function.Injective (fun b ↦ V b c)) →
    max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} := by
  intro y Q S M K hties
  have hkernel : M.IsCondKernel K := (joint_calibration P Z X hR β σ hσ b ε hmb hmε hε hbε
    scale hs A hmA hA proc stat hstat).1
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hQ : Measurable Q := (summary_measurable Z X).comp hy
  have hS : Measurable S := by
    apply (jointStat_measurable proc stat hstat).comp
    apply hQ.prodMk
    apply Measurable.of_eval
    intro j
    exact (hs.comp hQ).inv.smul (MatrixMeasurability.measurable_mulVec _ _
      ((measurable_pi_apply j).comp (hmA.comp hQ)) hy)
  have : IsProbabilityMeasure M :=
    ⟨by rw [Measure.map_apply (hQ.prodMk hS) MeasurableSet.univ]; simp⟩
  rw [VectorReferenceKernel.original_joint_with_references M K K hkernel B]
  set Sset := {z : (C → ℝ) × (Fin B → C → ℝ) | ScaleRankLaw.pvalue B z ≤ α}
  have hSm : MeasurableSet Sset :=
    measurableSet_le (ScaleRankLaw.pvalue_measurable B) measurable_const
  change _ ≤ (M.fst ⊗ₘ VectorReferenceKernel.experiment K K B).real {z | z.2 ∈ Sset}
  rw [VectorReferenceKernel.unconditional_event M.fst K K B Sset hSm]
  have hm := VectorReferenceKernel.event_probability_measurable K K B Sset hSm
  have hi : Integrable (fun e ↦ ((K e).prod (Measure.pi (fun _ : Fin B ↦ K e))).real Sset)
      M.fst :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun e ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one))
  have hh := integral_mono_ae (integrable_const
    (max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ))) hi
    (hties.mono (fun q hq ↦ iid_minp_lower (K q) B hα0 hα1 hq))
  simpa using hh

/-- **The numerical example after Proposition `prop:finite-rank-main`**: with
`B = 999` and five scale columns, the rejection probability of the minimum-`p`
rule at level `0.05` lies in `[0.046, 0.050]` for independent rows with a
common law when the statistics of each column are almost surely pairwise
distinct (the upper bound holds without that condition). -/
theorem minp_example_B999 (ν : Measure (Fin 5 → ℝ)) [IsProbabilityMeasure ν]
    (hties : ∀ᵐ V ∂(Measure.pi (fun _ : Fin (999 + 1) ↦ ν)),
      ∀ c, Function.Injective (fun b ↦ V b c)) :
    0.046 ≤ (ν.prod (Measure.pi (fun _ : Fin 999 ↦ ν))).real
        {z | ScaleRankLaw.pvalue 999 z ≤ 0.05} ∧
      (ν.prod (Measure.pi (fun _ : Fin 999 ↦ ν))).real
        {z | ScaleRankLaw.pvalue 999 z ≤ 0.05} ≤ 0.050 := by
  have hfloor : ⌊(0.05 : ℝ) * ((999 + 1 : ℕ) : ℝ)⌋₊ = 50 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hlo := iid_minp_lower ν 999 (α := 0.05) (by norm_num) (by norm_num) hties
  have hhi := SphericalRankCalibration.pvalue_conservative ν 999 0.05 (by norm_num) (by norm_num)
  rw [hfloor, Fintype.card_fin] at hlo
  rw [hfloor] at hhi
  constructor
  · refine le_trans (le_of_eq ?_) hlo
    norm_num
  · refine hhi.trans (le_of_eq ?_)
    norm_num

end EP

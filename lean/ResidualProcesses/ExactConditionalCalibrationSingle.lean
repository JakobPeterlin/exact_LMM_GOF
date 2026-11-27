import ResidualProcesses.ExactConditionalCalibration

/-! Single-column plus-one `p`-value and tie-free exactness.

For a scalar statistic the symmetric rule is the ordinary plus-one `p`-value
`p̂ = (1 + #{b : T_b ≥ T_0})/(B+1)`. Conditionally on the summaries the
`B+1` statistics are iid, so `P(p̂ ≤ α | H) ≤ ⌊α(B+1)⌋/(B+1)` for every
`α ≥ 0` (ties allowed), with equality when the conditional law has no atoms;
both integrate to the unconditional experiment. For the symmetric
minimum-`p` rule over `J` columns with atomless marginals the conditional
rejection probability lies in `[(⌊α(B+1)⌋+1−J)/(B+1), ⌊α(B+1)⌋/(B+1)]`. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option autoImplicit false

namespace ResidualProcesses
namespace ExactConditionalCalibrationSingle

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces RandomLMMKernels
  VectorReferenceKernel ExactConditionalCalibration DataDrivenRanks FiniteRankCalibration
  ScaleRankStability

/-! ### Rank facts for an arbitrary scalar law -/

/-- The separate primary/reference product and the `B+1`-row iid law assign the
same probability to the plus-one rejection event. -/
theorem single_rejection_pi (ν : Measure ℝ) [IsProbabilityMeasure ν] (B k : ℕ) :
    (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))) (SingleRankReplacement.rejection B k)=
      (Measure.pi (fun _ : Fin (B+1) ↦ ν)) {z | rank (fun b ↦ -z b) 0 ≤ k} := by
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ ν) 0).hasLaw
  have he := hs.measure_eq (p := fun z : ℝ × (Fin B → ℝ) ↦ z ∈ SingleRankReplacement.rejection B k)
    (IndependentReferenceKernel.rejection_event_measurable B k)
  have hpre : {z : Fin (B+1) → ℝ | (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B+1) ↦ ℝ) 0 z) ∈
      SingleRankReplacement.rejection B k}={z | rank (fun b ↦ -z b) 0 ≤ k} := by
    ext z
    simp only [SingleRankReplacement.rejection,Set.mem_ofPred_eq,plus_one_count]
    rfl
  rw [hpre] at he
  simpa only [Set.ofPred_mem_eq] using he.symm

/-- The plus-one rank is conservative at every integer cutoff, with any ties. -/
theorem single_rejection_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (B k : ℕ) :
    (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real (SingleRankReplacement.rejection B k) ≤
      (k : ℝ)/(B+1 : ℕ) := by
  have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
  rcases le_or_gt k (B+1) with hk | hk
  · have hh := iid_rank_conservative (r := Fin (B+1)) ν (fun z b ↦ -z b)
      (Measurable.of_eval (fun b ↦ (measurable_pi_apply b).neg)) (fun _ _ ↦ rfl) 0 k
      (by simpa using hk)
    rw [← single_rejection_pi ν B k,Fintype.card_fin] at hh
    have hh' := ENNReal.toReal_mono (by finiteness) hh
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast] at hh'
    rw [le_div_iff₀ hN,mul_comm]
    exact hh'
  · calc (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real (SingleRankReplacement.rejection B k)
        ≤ 1 := measureReal_le_one
      _ ≤ (k : ℝ)/(B+1 : ℕ) := by
        rw [le_div_iff₀ hN,one_mul]
        exact_mod_cast hk.le

/-- Without atoms the plus-one rank is exactly uniform at every cutoff `k ≤ B+1`. -/
theorem single_rejection_exact (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (B k : ℕ) (hk : k ≤ B+1) :
    (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real (SingleRankReplacement.rejection B k)=
      (k : ℝ)/(B+1 : ℕ) := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    rw [RankRounding.zero_rejection,measureReal_empty]
    simp
  rcases lt_or_eq_of_le hk with hlt | heq
  · exact SingleRankReplacement.reference_exact ν B k hpos (by omega)
  · subst heq
    have huniv : SingleRankReplacement.rejection B (B+1)=Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      change 1+(univ.filter (fun i : Fin B ↦ z.1 ≤ z.2 i)).card ≤ B+1
      have hh := Finset.card_filter_le (univ : Finset (Fin B)) (fun i ↦ z.1 ≤ z.2 i)
      simp only [Finset.card_univ,Fintype.card_fin] at hh
      omega
    rw [huniv,probReal_univ]
    exact (div_self (by positivity)).symm

/-- The implemented plus-one `p`-value event is the integer-cutoff event. -/
theorem pvalue_event (B : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    {z : ℝ × (Fin B → ℝ) | ((1+(univ.filter (fun i ↦ z.1 ≤ z.2 i)).card : ℕ) : ℝ)/(B+1 : ℕ) ≤ α}=
      SingleRankReplacement.rejection B ⌊α*(B+1 : ℕ)⌋₊ := by
  ext z
  exact RankRounding.pvalue_rejection B α hα z.1 z.2

theorem floor_le_succ (B : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) : ⌊α*(B+1 : ℕ)⌋₊ ≤ B+1 := by
  have hN : (0 : ℝ) ≤ (B+1 : ℕ) := by positivity
  have hf : (⌊α*(B+1 : ℕ)⌋₊ : ℝ) ≤ (B+1 : ℕ) :=
    (Nat.floor_le (mul_nonneg hα hN)).trans (by nlinarith)
  exact_mod_cast hf

/-- Conditional single-column bound in `p`-value form. -/
theorem single_pvalue_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real
      {z | ((1+(univ.filter (fun i ↦ z.1 ≤ z.2 i)).card : ℕ) : ℝ)/(B+1 : ℕ) ≤ α} ≤
      (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ) := by
  rw [pvalue_event B α hα]
  exact single_rejection_le ν B _

/-- Conditional single-column equality in `p`-value form without atoms. -/
theorem single_pvalue_exact (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (B : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real
      {z | ((1+(univ.filter (fun i ↦ z.1 ≤ z.2 i)).card : ℕ) : ℝ)/(B+1 : ℕ) ≤ α}=
      (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ) := by
  rw [pvalue_event B α hα]
  exact single_rejection_exact ν B _ (floor_le_succ B α hα hα1)

/-! ### Tie-free interval for the symmetric minimum-`p` rule -/

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The product and the `B+1`-row iid law agree on the symmetric rank event. -/
theorem product_rank_pi (ν : Measure (J → ℝ)) [IsProbabilityMeasure ν] (B k : ℕ) :
    (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))) (ScaleRankLaw.rejection B k)=
      (Measure.pi (fun _ : Fin (B+1) ↦ ν)) {z | rank (scaleScore z) 0 ≤ k} := by
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ ν) 0).hasLaw
  have he := hs.measure_eq (p := fun z : (J → ℝ) × (Fin B → J → ℝ) ↦ z ∈ ScaleRankLaw.rejection B k)
    (ScaleRankLaw.rejection_measurable B k)
  have harr (z : Fin (B+1) → J → ℝ) : array B (z 0) (fun b ↦ z b.succ)=z := by
    funext b
    refine Fin.cases ?_ (fun j ↦ ?_) b <;> rfl
  change (Measure.pi (fun _ : Fin (B+1) ↦ ν))
    {z | rank (scaleScore (array B (z 0) (fun b ↦ z b.succ))) 0 ≤ k}=_ at he
  simp only [harr] at he
  simpa only [Set.ofPred_mem_eq] using he.symm

/-- Lemma S-exchangeable with Lemma S-ties for the minimum-`p` rule: with
atomless marginal columns the rejection probability at cutoff `k ≤ B+1` is at
least `(k+1−J)/(B+1)`. -/
theorem minp_rejection_ge (ν : Measure (J → ℝ)) [IsProbabilityMeasure ν]
    (hatom : ∀ j, NullSingletonClass (ν.map (fun x ↦ x j))) (B k : ℕ) (hk : k ≤ B+1) :
    (k : ℝ)+1 ≤ (B+1 : ℕ)*(ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real
      (ScaleRankLaw.rejection B k)+Fintype.card J := by
  have hh := (iid_scale_rank_bounds (r := Fin (B+1)) ν id measurable_id hatom 0 k
    (by simpa using hk)).1
  change (k : ℝ≥0∞)+1 ≤ (Fintype.card (Fin (B+1)) : ℝ≥0∞)*
    (Measure.pi (fun _ : Fin (B+1) ↦ ν)) {z | rank (scaleScore z) 0 ≤ k}+Fintype.card J at hh
  rw [← product_rank_pi ν B k,Fintype.card_fin] at hh
  have hh' := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
      (ENNReal.natCast_ne_top _),ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,ENNReal.toReal_one] at hh'
  exact hh'

/-- Tie-free interval for the symmetric minimum-`p` rule over `J` columns:
`(⌊α(B+1)⌋+1−J)/(B+1) ≤ P(p̂ ≤ α) ≤ ⌊α(B+1)⌋/(B+1)`; the upper bound needs
no atomlessness. -/
theorem minp_pvalue_interval (ν : Measure (J → ℝ)) [IsProbabilityMeasure ν]
    (hatom : ∀ j, NullSingletonClass (ν.map (fun x ↦ x j)))
    (B : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)+1-Fintype.card J)/(B+1 : ℕ) ≤
      (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real {z | ScaleRankLaw.pvalue B z ≤ α} ∧
    (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real {z | ScaleRankLaw.pvalue B z ≤ α} ≤
      (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ) := by
  refine ⟨?_,SphericalRankCalibration.pvalue_conservative ν B α hα hα1⟩
  have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
  have he : {z : (J → ℝ) × (Fin B → J → ℝ) | ScaleRankLaw.pvalue B z ≤ α}=
      ScaleRankLaw.rejection B ⌊α*(B+1 : ℕ)⌋₊ := by
    ext z
    exact (div_le_iff₀ hN).trans (Nat.le_floor_iff (mul_nonneg hα hN.le)).symm
  rw [he,div_le_iff₀ hN]
  have hh := minp_rejection_ge ν hatom B ⌊α*(B+1 : ℕ)⌋₊ (floor_le_succ B α hα hα1)
  linarith

/-! ### The single-column exact calibration theorem -/

variable {ι κ p a : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype a]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact conditional calibration of the single-column plus-one `p`-value
`p̂ = (1 + #{b : T_b ≥ T_0})/(B+1)` for an arbitrary fixed design and any
measurable scalar statistic of the fitted marks and the summaries: the
conditional law of the actual statistic is the reference kernel; the
conditional and unconditional rejection probabilities are at most
`⌊α(B+1)⌋/(B+1)` (all ties allowed), and equal to it when the conditional
law has no atoms (for the unconditional statement: almost surely). -/
theorem exact_conditional_calibration_single
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hmA : Measurable A)
    (hA : ∀ q j, A q j*noiseProjection Z X=noiseProjection Z X)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → ℝ) (hT : Measurable T) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ T (Q ω,fun j ↦ (scale (Q ω))⁻¹ • (A (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω,S ω))
    let K := referenceKernel Z X scale hs A hmA T hT
    let pval := fun B : ℕ ↦ fun z : ℝ × (Fin B → ℝ) ↦
      ((1+(univ.filter (fun i ↦ z.1 ≤ z.2 i)).card : ℕ) : ℝ)/(B+1 : ℕ)
    M.IsCondKernel K ∧
    (∀ q, K q=(standardNormalLaw ι).map (fun ξ ↦ T (q,referenceMarks Z X scale A q ξ))) ∧
    (∀ q B α, 0 ≤ α →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real {z | pval B z ≤ α} ≤
        (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 → NullSingletonClass (K q) →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real {z | pval B z ≤ α}=
        (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ B α, 0 ≤ α →
      ((M ⊗ₘ (rows K B).prodMkRight ℝ).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × ℝ) × (Fin B → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × (ℝ × (Fin B → ℝ)))).real
        {z | pval B z.2 ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 → (∀ᵐ q ∂M.fst, NullSingletonClass (K q)) →
      ((M ⊗ₘ (rows K B).prodMkRight ℝ).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × ℝ) × (Fin B → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × (ℝ × (Fin B → ℝ)))).real
        {z | pval B z.2 ≤ α}=(⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) := by
  intro y Q S M K pval
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hQ : Measurable Q := (summary_measurable Z X).comp hy
  have hS : Measurable S := by
    apply hT.comp
    apply hQ.prodMk
    apply Measurable.of_eval
    intro j
    exact (hs.comp hQ).inv.smul (MatrixMeasurability.measurable_mulVec _ _
      ((measurable_pi_apply j).comp (hmA.comp hQ)) hy)
  have : IsProbabilityMeasure M :=
    ⟨by rw [Measure.map_apply (hQ.prodMk hS) MeasurableSet.univ]; simp⟩
  have hkernel : M.IsCondKernel K :=
    actual_statistic_conditional_kernel P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs A hmA hA T hT
  have hset B α (hα : 0 ≤ α) : {z : ((ι → ℝ) × ℝ) × (ℝ × (Fin B → ℝ)) | pval B z.2 ≤ α}=
      {z | z.2 ∈ SingleRankReplacement.rejection B ⌊α*(B+1 : ℕ)⌋₊} := by
    ext z
    exact RankRounding.pvalue_rejection B α hα z.2.1 z.2.2
  have hconst (B : ℕ) (α : ℝ) : ∫ _q, ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∂M.fst=
      (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ) := by
    rw [integral_const,probReal_univ,one_smul]
  have hS' B k : MeasurableSet (SingleRankReplacement.rejection B k) :=
    IndependentReferenceKernel.rejection_event_measurable B k
  have hjoint B k : ((M ⊗ₘ (rows K B).prodMkRight ℝ).map
      (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × ℝ) × (Fin B → ℝ) ≃ᵐ
        ((ι → ℝ) × ℝ) × (ℝ × (Fin B → ℝ)))).real
      {z | z.2 ∈ SingleRankReplacement.rejection B k}=
      ∫ q, ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        (SingleRankReplacement.rejection B k) ∂M.fst := by
    rw [original_joint_with_references M K K hkernel B]
    exact unconditional_event M.fst K K B _ (hS' B k)
  have hint B k : Integrable (fun q ↦ ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
      (SingleRankReplacement.rejection B k)) M.fst :=
    Integrable.of_bound (event_probability_measurable K K B _ (hS' B k)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun q ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one))
  refine ⟨hkernel,fun q ↦ reference_kernel_apply Z X scale hs A hmA T hT q,?_,?_,?_,?_⟩
  · intro q B α hα
    exact single_pvalue_le (K q) B α hα
  · intro q B α hα hα1 hatom
    exact single_pvalue_exact (K q) B α hα hα1
  · intro B α hα
    rw [hset B α hα,hjoint]
    have hh := integral_mono (hint B _) (integrable_const ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)))
      (fun q ↦ single_rejection_le (K q) B ⌊α*(B+1 : ℕ)⌋₊)
    exact hh.trans_eq (hconst B α)
  · intro B α hα hα1 hatom
    rw [hset B α hα,hjoint]
    have hae : (fun q ↦ ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        (SingleRankReplacement.rejection B ⌊α*(B+1 : ℕ)⌋₊)) =ᵐ[M.fst]
        (fun _ ↦ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) := by
      filter_upwards [hatom] with q hq
      exact single_rejection_exact (K q) B _ (floor_le_succ B α hα hα1)
    rw [integral_congr_ae hae]
    exact hconst B α

end ExactConditionalCalibrationSingle
end ResidualProcesses

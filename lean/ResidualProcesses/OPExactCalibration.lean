import ResidualProcesses.OPExchangeability
import ResidualProcesses.NonGaussianProjectedOracleDesign

/-! # Exact calibration of the within-group permutation reference `O_P` at the true parameters

Theorem 1 of `op_theory.tex` (folder `paper_OGP`). A random-effect design whose columns are constant within
the blocks of a partition (`BlockConstantDesign`: nested random intercepts with the finest groups as blocks,
crossed random intercepts with replicated cells as blocks, random slopes on block-constant covariates),
errors `ε` with an iid law `μ₀` (any law) independent of the random effects `b` (any law); the oracle
ordering `y^{O_S} = Xβ + H_S (Zb + σε)` and marks `σ⁻¹ R ε`, where `H_S = C_S V⁻¹` is the BLUP matrix
(`LMMOracle.predictor`) and `R` the projection off `[Z, X]` (`ProjectedLikelihood.noiseProjection`).

* `blockGroup grp`: the subgroup of permutations of the observations that map every block onto itself;
  `predictor_comp_mem`: the BLUP is invariant under them (`predictor_blockMean_of_blockConstant`, the
  argument of `design_predictor_blockMean` of the nested-intercept module under the weaker hypothesis).
* `act`: a block permutation acts on the data `(b, ε)` by permuting the errors; `stat_act`: the statistic
  of the permuted sample is the statistic of the observed ordering with the permuted marks
  `σ⁻¹ R (ε ∘ τ)`, so the `O_P` vector `opVec` (`opVec_zero`, `opVec_succ`) is the vector of statistics
  of the permuted samples (`opVec_eq_refVec`).
* `law_invariant`: the joint law of `(b, ε ∘ τ)` is that of `(b, ε)` (`law_comp_perm`).
* `op_exchangeable`: on the product of the sample space with `B` independent uniform block
  permutations, the vector (actual statistic, `B` reference statistics) is exchangeable;
  `op_exact_calibration`: the symmetric minimum-`p` rule over the columns of `T` is conservative at
  `⌊α(B+1)⌋/(B+1)` for every `B`, `n`, block configuration, random-effect law and error law;
  `op_exact_calibration_nested` is the nested random-intercept case.

The implemented test with estimated parameters (Theorem 2 of the note) is not formalised. -/

open MeasureTheory ProbabilityTheory Finset Matrix
open ResidualProcesses.NonGaussianProjectedOracle ResidualProcesses.OPExchangeability

namespace ResidualProcesses
namespace OPExact

/-! ### The group of within-group permutations -/

section Group

variable {ι G : Type*} (grp : ι → G)

/-- Permutations of the observations that preserve every finest group. -/
def blockGroup : Subgroup (Equiv.Perm ι) where
  carrier := {τ | ∀ i, grp (τ i) = grp i}
  mul_mem' := by
    intro a b ha hb i
    have ha' : ∀ i, grp (a i) = grp i := ha
    have hb' : ∀ i, grp (b i) = grp i := hb
    rw [Equiv.Perm.mul_apply, ha', hb']
  one_mem' := fun i ↦ by simp
  inv_mem' := by
    intro a ha i
    have ha' : ∀ i, grp (a i) = grp i := ha
    have := ha' (a⁻¹ i)
    simpa using this.symm

theorem mem_blockGroup (τ : Equiv.Perm ι) : τ ∈ blockGroup grp ↔ ∀ i, grp (τ i) = grp i := Iff.rfl

instance blockGroup_decidableMem [Fintype ι] [DecidableEq G] (τ : Equiv.Perm ι) :
    Decidable (τ ∈ blockGroup grp) :=
  inferInstanceAs (Decidable (∀ i, grp (τ i) = grp i))

instance blockGroup_measurableSpace : MeasurableSpace ↥(blockGroup grp) := ⊤

instance blockGroup_measurableSingletonClass : MeasurableSingletonClass ↥(blockGroup grp) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

instance blockGroup_nonempty : Nonempty ↥(blockGroup grp) := ⟨1⟩

end Group

/-! ### Invariance of the oracle ordering

Only the first clause of `NestedInterceptDesign` is needed: every column of the random-effect design is
constant within the blocks. This covers nested random intercepts (blocks the finest groups), crossed random
intercepts with replicated cells (blocks the cells of the cross-classification) and random slopes on
covariates that are constant within the blocks. -/

section Invariance

variable {ι κ p G : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype p]
  [DecidableEq p] [Fintype G] [DecidableEq G] (grp : ι → G)

/-- Every column of `Z` is constant within the blocks of `grp`. -/
def BlockConstantDesign (Z : Matrix ι κ ℝ) : Prop := ∀ i i' c, grp i = grp i' → Z i c = Z i' c

theorem blockConstant_of_nested {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z) :
    BlockConstantDesign grp Z := hZ.const

/-- The random-effect design is orthogonal to the within-block deviations. -/
theorem transpose_withinDev_of_blockConstant {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z)
    (x : ι → ℝ) : Z.transpose *ᵥ withinDev grp x = 0 := by
  funext c
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  rw [← Fintype.sum_fiberwise grp]
  apply Finset.sum_eq_zero
  intro g _
  by_cases hne : Nonempty {i // grp i = g}
  · obtain ⟨i₀⟩ := hne
    have hz : ∀ j : {i // grp i = g}, Z j c = Z i₀ c :=
      fun j ↦ hZ _ _ c (j.property.trans i₀.property.symm)
    simp only [hz, ← Finset.mul_sum, block_sum_withinDev, mul_zero]
  · rw [not_nonempty_iff] at hne
    exact Finset.sum_of_isEmpty _

/-- The BLUP matrix annihilates the within-block deviations. -/
theorem predictor_withinDev_of_blockConstant {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (x : ι → ℝ) :
    LMMOracle.predictor Z Λ ΛS *ᵥ withinDev grp x = 0 := by
  have hzt := transpose_withinDev_of_blockConstant grp hZ x
  have hC : ∀ Λ' : Matrix κ κ ℝ, LMMOracle.contribution Z Λ' *ᵥ withinDev grp x = 0 := by
    intro Λ'
    rw [LMMOracle.contribution, ← Matrix.mulVec_mulVec, hzt, Matrix.mulVec_zero]
  have hV : LMMOracle.relativeCovariance Z Λ *ᵥ withinDev grp x = withinDev grp x := by
    rw [LMMOracle.relativeCovariance, Matrix.add_mulVec, Matrix.one_mulVec, hC, add_zero]
  have hinv : (LMMOracle.relativeCovariance Z Λ)⁻¹ * LMMOracle.relativeCovariance Z Λ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
      (LMMOracle.relative_covariance_posDef Z Λ hΛ).isUnit)
  have hVi : (LMMOracle.relativeCovariance Z Λ)⁻¹ *ᵥ withinDev grp x = withinDev grp x := by
    conv_lhs => rw [← hV]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [LMMOracle.predictor, ← Matrix.mulVec_mulVec, hVi, hC]

/-- The BLUP depends on a vector only through its block means. -/
theorem predictor_blockMean_of_blockConstant {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (x : ι → ℝ) :
    LMMOracle.predictor Z Λ ΛS *ᵥ x =
      LMMOracle.predictor Z Λ ΛS *ᵥ (fun i ↦ blockMean grp x (grp i)) := by
  conv_lhs => rw [design_eq_mean_add_withinDev grp x]
  rw [Matrix.mulVec_add, predictor_withinDev_of_blockConstant grp hZ Λ ΛS hΛ x, add_zero]

theorem blockMean_comp_mem (τ : Equiv.Perm ι) (hτ : τ ∈ blockGroup grp) (x : ι → ℝ) (g : G) :
    blockMean grp (x ∘ τ) g = blockMean grp x g := by
  unfold blockMean
  congr 1
  have hτ' : ∀ i, grp (τ i) = grp i := hτ
  let e : {i // grp i = g} ≃ {i // grp i = g} :=
    Equiv.subtypeEquiv τ (fun i ↦ by rw [hτ' i])
  exact Fintype.sum_equiv e (fun j ↦ (x ∘ τ) j) (fun j ↦ x j) (fun j ↦ rfl)

/-- The BLUP matrix of a block-constant design is invariant under within-block permutations. -/
theorem predictor_comp_mem {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (τ : Equiv.Perm ι) (hτ : τ ∈ blockGroup grp)
    (x : ι → ℝ) : LMMOracle.predictor Z Λ ΛS *ᵥ (x ∘ τ) = LMMOracle.predictor Z Λ ΛS *ᵥ x := by
  rw [predictor_blockMean_of_blockConstant grp hZ Λ ΛS hΛ (x ∘ τ),
    predictor_blockMean_of_blockConstant grp hZ Λ ΛS hΛ x]
  congr 1
  funext i
  exact blockMean_comp_mem grp τ hτ x (grp i)

/-- The oracle ordering `Xβ + H_S (Zb + σε)` as a function of the data `(b, ε)`. -/
noncomputable def ordering (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ)
    (σ : ℝ) (q : (κ → ℝ) × (ι → ℝ)) : ι → ℝ :=
  X *ᵥ β + LMMOracle.predictor Z Λ ΛS *ᵥ (Z *ᵥ q.1 + σ • q.2)

/-- The projected marks `σ⁻¹ R e`. -/
noncomputable def marks (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (σ : ℝ) (e : ι → ℝ) : ι → ℝ :=
  σ⁻¹ • (ProjectedLikelihood.noiseProjection Z X *ᵥ e)

/-- The action of a block permutation on the data: the errors are permuted. -/
def act (q : (κ → ℝ) × (ι → ℝ)) (τ : ↥(blockGroup grp)) : (κ → ℝ) × (ι → ℝ) :=
  (q.1, q.2 ∘ ⇑(τ : Equiv.Perm ι))

theorem ordering_act {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z) (X : Matrix ι p ℝ)
    (β : p → ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ) (q : (κ → ℝ) × (ι → ℝ))
    (τ : ↥(blockGroup grp)) : ordering X β Z Λ ΛS σ (act grp q τ) = ordering X β Z Λ ΛS σ q := by
  simp only [ordering, act, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [predictor_comp_mem grp hZ Λ ΛS hΛ τ τ.property]

theorem act_one (q : (κ → ℝ) × (ι → ℝ)) : act grp q 1 = q := by
  simp [act]

theorem act_mul (g h : ↥(blockGroup grp)) (q : (κ → ℝ) × (ι → ℝ)) :
    act grp (act grp q g) h = act grp q (g * h) := by
  refine Prod.ext rfl ?_
  funext i
  simp [act, Subgroup.coe_mul]

theorem act_measurable (τ : ↥(blockGroup grp)) :
    Measurable (fun q : (κ → ℝ) × (ι → ℝ) ↦ act grp q τ) :=
  measurable_fst.prodMk ((measurable_comp_perm (τ : Equiv.Perm ι)).comp measurable_snd)

theorem ordering_measurable (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ)
    (σ : ℝ) : Measurable (ordering X β Z Λ ΛS σ) := by
  unfold ordering
  refine Continuous.measurable ?_
  fun_prop

theorem marks_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (σ : ℝ) :
    Measurable (marks Z X σ) := by
  unfold marks
  refine Continuous.measurable ?_
  fun_prop

end Invariance

/-! ### The exact calibration -/

section Main

variable {ι κ p G J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype p]
  [DecidableEq p] [Fintype G] [DecidableEq G] [Fintype J] [Nonempty J]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The statistic of a data point: `T` applied to the oracle ordering and the projected marks. -/
noncomputable def stat (grp : ι → G) (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (σ : ℝ) (T : (ι → ℝ) × (ι → ℝ) → J → ℝ)
    (q : (κ → ℝ) × (ι → ℝ)) : J → ℝ :=
  T (ordering X β Z Λ ΛS σ q, marks Z X σ q.2)

/-- The statistic of the permuted data is the statistic of the observed ordering with the permuted
marks. -/
theorem stat_act (grp : ι → G) {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z)
    (X : Matrix ι p ℝ) (β : p → ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ)
    (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (q : (κ → ℝ) × (ι → ℝ)) (τ : ↥(blockGroup grp)) :
    stat grp X β Z Λ ΛS σ T (act grp q τ) =
      T (ordering X β Z Λ ΛS σ q, marks Z X σ (q.2 ∘ ⇑(τ : Equiv.Perm ι))) := by
  unfold stat
  rw [ordering_act grp hZ X β Λ ΛS hΛ σ q τ]
  rfl

theorem stat_measurable (grp : ι → G) (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (σ : ℝ) (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (hT : Measurable T) :
    Measurable (stat grp X β Z Λ ΛS σ T) :=
  hT.comp ((ordering_measurable X β Z Λ ΛS σ).prodMk ((marks_measurable Z X σ).comp measurable_snd))

/-- The joint law of `(b, ε)` is invariant under block permutations of the errors. -/
theorem law_invariant (grp : ι → G) (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → κ → ℝ)
    (ε : Ω → ι → ℝ) (hb : Measurable b) (hε : Measurable ε) (hind : IndepFun b ε P)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (hlaw : P.map ε = Measure.pi (fun _ ↦ μ₀))
    (τ : ↥(blockGroup grp)) :
    (P.map (fun ω ↦ (b ω, ε ω))).map (fun q ↦ act grp q τ) = P.map (fun ω ↦ (b ω, ε ω)) := by
  rw [Measure.map_map (act_measurable grp τ) (hb.prodMk hε)]
  exact law_comp_perm P b ε hb hε hind μ₀ hlaw (τ : Equiv.Perm ι)

/-- The data of the randomised test: `B` block permutations and the sample `(b, ε)`. -/
def dataMap (grp : ι → G) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ) (B : ℕ)
    (w : Ω × (Fin B → ↥(blockGroup grp))) : (Fin B → ↥(blockGroup grp)) × ((κ → ℝ) × (ι → ℝ)) :=
  (w.2, (b w.1, ε w.1))

theorem dataMap_measurable (grp : ι → G) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ) (hb : Measurable b)
    (hε : Measurable ε) (B : ℕ) : Measurable (dataMap grp b ε B) :=
  measurable_snd.prodMk ((hb.prodMk hε).comp measurable_fst)

/-- Under `P ⊗ uniform`, the data map has the law `uniform ⊗ law(b, ε)`. -/
theorem dataMap_law (grp : ι → G) (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → κ → ℝ)
    (ε : Ω → ι → ℝ) (hb : Measurable b) (hε : Measurable ε) (B : ℕ) :
    (P.prod (uniform (Fin B → ↥(blockGroup grp)))).map (dataMap grp b ε B) =
      (uniform (Fin B → ↥(blockGroup grp))).prod (P.map (fun ω ↦ (b ω, ε ω))) := by
  have h1 : dataMap grp b ε B = Prod.map id (fun ω ↦ (b ω, ε ω)) ∘ Prod.swap := by
    funext w; rfl
  rw [h1, ← Measure.map_map (measurable_id.prodMap (hb.prodMk hε)) measurable_swap,
    Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id (hb.prodMk hε), Measure.map_id]

/-- The vector of the actual statistic (coordinate `0`) and the `B` reference statistics. -/
noncomputable def refVec (grp : ι → G) (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (σ : ℝ) (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (b : Ω → κ → ℝ)
    (ε : Ω → ι → ℝ) (B : ℕ) : Ω × (Fin B → ↥(blockGroup grp)) → Fin (B+1) → J → ℝ :=
  vec (fun τ q ↦ act grp q τ) (stat grp X β Z Λ ΛS σ T) B ∘ dataMap grp b ε B

/-- **The `O_P` statistic vector**: coordinate `0` is the statistic of the observed ordering with the
marks `σ⁻¹ R ε`, coordinate `k+1` the statistic of the same ordering with the permuted marks
`σ⁻¹ R (ε ∘ τ_k)`, `τ_1, …, τ_B` the block permutations drawn. -/
noncomputable def opVec (grp : ι → G) (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (σ : ℝ) (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (b : Ω → κ → ℝ)
    (ε : Ω → ι → ℝ) (B : ℕ) (w : Ω × (Fin B → ↥(blockGroup grp))) : Fin (B+1) → J → ℝ :=
  fun k ↦ T (ordering X β Z Λ ΛS σ (b w.1, ε w.1),
    marks Z X σ (ε w.1 ∘ ⇑((ext B w.2 k : ↥(blockGroup grp)) : Equiv.Perm ι)))

theorem opVec_zero (grp : ι → G) (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (σ : ℝ) (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (b : Ω → κ → ℝ)
    (ε : Ω → ι → ℝ) (B : ℕ) (w : Ω × (Fin B → ↥(blockGroup grp))) :
    opVec grp X β Z Λ ΛS σ T b ε B w 0 =
      T (ordering X β Z Λ ΛS σ (b w.1, ε w.1), marks Z X σ (ε w.1)) := by
  simp [opVec]

theorem opVec_succ (grp : ι → G) (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (σ : ℝ) (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (b : Ω → κ → ℝ)
    (ε : Ω → ι → ℝ) (B : ℕ) (w : Ω × (Fin B → ↥(blockGroup grp))) (k : Fin B) :
    opVec grp X β Z Λ ΛS σ T b ε B w k.succ =
      T (ordering X β Z Λ ΛS σ (b w.1, ε w.1),
        marks Z X σ (ε w.1 ∘ ⇑((w.2 k : ↥(blockGroup grp)) : Equiv.Perm ι))) := by
  simp [opVec]

/-- Under the nested-intercept design the `O_P` vector is the vector of statistics of the permuted
samples: this is where the invariance of the ordering enters. -/
theorem opVec_eq_refVec (grp : ι → G) {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z)
    (X : Matrix ι p ℝ) (β : p → ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ)
    (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ) (B : ℕ) :
    opVec grp X β Z Λ ΛS σ T b ε B = refVec grp X β Z Λ ΛS σ T b ε B := by
  funext w k
  exact (stat_act grp hZ X β Λ ΛS hΛ σ T (b w.1, ε w.1) (ext B w.2 k)).symm

theorem refVec_measurable (grp : ι → G) (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (σ : ℝ) (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (hT : Measurable T)
    (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ) (hb : Measurable b) (hε : Measurable ε) (B : ℕ) :
    Measurable (refVec grp X β Z Λ ΛS σ T b ε B) :=
  (vec_measurable (fun τ q ↦ act grp q τ) (act_measurable grp) (stat grp X β Z Λ ΛS σ T)
    (stat_measurable grp X β Z Λ ΛS σ T hT) B).comp (dataMap_measurable grp b ε hb hε B)

theorem refVec_law (grp : ι → G) (X : Matrix ι p ℝ) (β : p → ℝ) (Z : Matrix ι κ ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (σ : ℝ) (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (hT : Measurable T)
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hb : Measurable b) (hε : Measurable ε) (B : ℕ) :
    (P.prod (uniform (Fin B → ↥(blockGroup grp)))).map (refVec grp X β Z Λ ΛS σ T b ε B) =
      ((uniform (Fin B → ↥(blockGroup grp))).prod (P.map (fun ω ↦ (b ω, ε ω)))).map
        (vec (fun τ q ↦ act grp q τ) (stat grp X β Z Λ ΛS σ T) B) := by
  unfold refVec
  rw [← Measure.map_map (vec_measurable (fun τ q ↦ act grp q τ) (act_measurable grp)
    (stat grp X β Z Λ ΛS σ T) (stat_measurable grp X β Z Λ ΛS σ T hT) B)
    (dataMap_measurable grp b ε hb hε B), dataMap_law grp P b ε hb hε B]

/-- **Exchangeability of the `O_P` statistic vector** (Theorem 1 of the note): on the product of the
sample space with `B` independent uniform block permutations, the vector of the actual statistic and
the `B` reference statistics `T(y^{O_S}, σ⁻¹ R (ε ∘ τ_k))` has a law invariant under every
permutation `ρ` of its coordinates. -/
theorem op_exchangeable (grp : ι → G) {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z)
    (X : Matrix ι p ℝ) (β : p → ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ)
    (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (hT : Measurable T)
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hb : Measurable b) (hε : Measurable ε) (hind : IndepFun b ε P)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (hlaw : P.map ε = Measure.pi (fun _ ↦ μ₀))
    (B : ℕ) (ρ : Equiv.Perm (Fin (B+1))) :
    ((P.prod (uniform (Fin B → ↥(blockGroup grp)))).map (opVec grp X β Z Λ ΛS σ T b ε B)).map
        (fun W ↦ W ∘ ρ) =
      (P.prod (uniform (Fin B → ↥(blockGroup grp)))).map (opVec grp X β Z Λ ΛS σ T b ε B) := by
  have : IsProbabilityMeasure (P.map (fun ω ↦ (b ω, ε ω))) :=
    ⟨by rw [Measure.map_apply (hb.prodMk hε) MeasurableSet.univ]; simp⟩
  rw [opVec_eq_refVec grp hZ X β Λ ΛS hΛ σ T b ε B, refVec_law grp X β Z Λ ΛS σ T hT P b ε hb hε B]
  exact exchangeable_of_invariant (fun τ q ↦ act grp q τ) (act_one grp) (act_mul grp)
    (act_measurable grp) (P.map (fun ω ↦ (b ω, ε ω))) (law_invariant grp P b ε hb hε hind μ₀ hlaw)
    (stat grp X β Z Λ ΛS σ T) (stat_measurable grp X β Z Λ ΛS σ T hT) B ρ

/-- **Exact calibration of `O_P` at the true parameters**: the symmetric minimum-`p` rule over the
columns of `T`, applied to the actual statistic and `B` within-group permutation references, rejects
at level `α` with probability at most `⌊α(B+1)⌋/(B+1)`, for every `B`, sample size, group
configuration, random-effect law and iid error law. -/
theorem op_exact_calibration (grp : ι → G) {Z : Matrix ι κ ℝ} (hZ : BlockConstantDesign grp Z)
    (X : Matrix ι p ℝ) (β : p → ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ)
    (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (hT : Measurable T)
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hb : Measurable b) (hε : Measurable ε) (hind : IndepFun b ε P)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (hlaw : P.map ε = Measure.pi (fun _ ↦ μ₀))
    (B : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (P.prod (uniform (Fin B → ↥(blockGroup grp)))).real
      {w | (DataDrivenRanks.rank (FiniteRankCalibration.scaleScore
        (opVec grp X β Z Λ ΛS σ T b ε B w)) 0 : ℝ) / (B+1 : ℕ) ≤ α} ≤
        (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) := by
  have : IsProbabilityMeasure (P.map (fun ω ↦ (b ω, ε ω))) :=
    ⟨by rw [Measure.map_apply (hb.prodMk hε) MeasurableSet.univ]; simp⟩
  have h1 : Measurable (fun W : Fin (B+1) → J → ℝ ↦
      DataDrivenRanks.rank (FiniteRankCalibration.scaleScore W) 0) :=
    (DataDrivenRanks.measurable_rank 0).comp FiniteRankCalibration.scale_score_measurable
  have h2 : Measurable (fun W : Fin (B+1) → J → ℝ ↦
      ((DataDrivenRanks.rank (FiniteRankCalibration.scaleScore W) 0 : ℕ) : ℝ)) :=
    measurable_from_nat.comp h1
  have hS : MeasurableSet {W : Fin (B+1) → J → ℝ |
      (DataDrivenRanks.rank (FiniteRankCalibration.scaleScore W) 0 : ℝ) / (B+1 : ℕ) ≤ α} :=
    measurableSet_le (h2.div_const _) measurable_const
  have hbound := minp_conservative_of_invariant (fun τ q ↦ act grp q τ) (act_one grp) (act_mul grp)
    (act_measurable grp) (P.map (fun ω ↦ (b ω, ε ω))) (law_invariant grp P b ε hb hε hind μ₀ hlaw)
    (stat grp X β Z Λ ΛS σ T) (stat_measurable grp X β Z Λ ΛS σ T hT) B hα0 hα1
  rw [← refVec_law grp X β Z Λ ΛS σ T hT P b ε hb hε B, measureReal_def,
    Measure.map_apply (refVec_measurable grp X β Z Λ ΛS σ T hT b ε hb hε B) hS,
    ← measureReal_def] at hbound
  rw [opVec_eq_refVec grp hZ X β Λ ΛS hΛ σ T b ε B]
  exact hbound

/-- The nested random-intercept case of `op_exact_calibration`. -/
theorem op_exact_calibration_nested (grp : ι → G) {Z : Matrix ι κ ℝ}
    (hZ : NestedInterceptDesign grp Z)
    (X : Matrix ι p ℝ) (β : p → ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ)
    (T : (ι → ℝ) × (ι → ℝ) → J → ℝ) (hT : Measurable T)
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hb : Measurable b) (hε : Measurable ε) (hind : IndepFun b ε P)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (hlaw : P.map ε = Measure.pi (fun _ ↦ μ₀))
    (B : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (P.prod (uniform (Fin B → ↥(blockGroup grp)))).real
      {w | (DataDrivenRanks.rank (FiniteRankCalibration.scaleScore
        (opVec grp X β Z Λ ΛS σ T b ε B w)) 0 : ℝ) / (B+1 : ℕ) ≤ α} ≤
        (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) :=
  op_exact_calibration grp (blockConstant_of_nested grp hZ) X β Λ ΛS hΛ σ T hT P b ε hb hε hind μ₀ hlaw B hα0 hα1

end Main

end OPExact
end ResidualProcesses

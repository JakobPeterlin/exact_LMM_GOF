import EPJoint
import ResidualProcesses.ExactConditionalCalibrationSingle
import ResidualProcesses.ExactConditionalCalibrationFO

/-! **Theorem `thm:exact-main`, Corollary `cor:joint-main` and Corollary
`cor:blind-main` as instances with the paper's mark maps.**

The paper's primary marks are `σ̂⁻¹ R M̂ y` for every projected process
(`R = I − [X, Z][X, Z]⁺ = noiseProjection Z X`, `M̂ = I − XΓ̂` the GLS residual
map at the fitted covariance `V̂ = I + Z Ĝ Zᵀ`) and `σ̂⁻¹ A M̂ y` for `F` with an
`H`-measurable whitener `A` satisfying `A R = R` (`markMap`, index `false` for
the projected marks and `true` for `F`).  The hypothesis `A_j R = R` of the
general calibration theorems is discharged here from Lemma `lem:residual-space`
(`GLSProjections.residual_fixes_combined`, `M̂ R = R`) and the idempotence of
`R`; `projected_marks_eq` is the identity `R M̂ = R`, so the projected marks are
`σ̂⁻¹ R y`.  The normalisation `A V̂ Aᵀ = I` of the printed statement is not used
by the calibration and is therefore not assumed.

Corollary `cor:blind-main` (`y = Xβ + v + σε` with `v ∈ col[X, Z]` almost
surely, of arbitrary law, independent of `ε`) is derived from the same theorems
applied with the random-effect design `[Z, X]`: `span_design` proves that this
design has the same projection `R`, the same residual dimension and the same
summaries `(Πy, ‖Ry‖²)`, and `span_coefficients` writes `v` as `[Z, X]` times a
measurable linear image of `v`. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace EP
namespace ExactInstances

open ResidualProcesses ExactConditionalCalibration ExactConditionalCalibrationSingle
  ProjectedLikelihood LikelihoodSummaries GaussianSubspaces RandomLMMKernels
  GLSProjections LMMOracle MatrixMeasurability

variable {Ω ι κ p C : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-! ### The paper's mark maps -/

/-- The fitted mark maps of the paper: `false ↦ R M̂` (every projected
process), `true ↦ A M̂` (`F` with the whitener `A`). -/
noncomputable def markMap (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ)
    (q : (ι → ℝ) × ℝ) (j : Bool) : Matrix ι ι ℝ :=
  if j then W q * residual X (relativeCovariance Z (G q))
  else noiseProjection Z X * residual X (relativeCovariance Z (G q))

/-- The projected mark map alone (`R M̂`), for Corollary `cor:blind-main`. -/
noncomputable def projMap (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (q : (ι → ℝ) × ℝ) (_ : Unit) : Matrix ι ι ℝ :=
  noiseProjection Z X * residual X (relativeCovariance Z (G q))

/-- `R M̂ = R` for every covariance (`R X = 0`): the projected marks are `σ̂⁻¹ R y`. -/
theorem projected_marks_eq (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ) :
    noiseProjection Z X * residual X V = noiseProjection Z X := by
  rw [GLSProjections.residual, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    show noiseProjection Z X * X = 0 from (ProjectionGeometry.augmented_annihilates Z X).2,
    Matrix.zero_mul, sub_zero]

theorem markMap_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ)
    (hW : Measurable W) (hG : Measurable G) : Measurable (markMap Z X W G) := by
  have hm := ExactConditionalCalibrationFO.fitted_residual_measurable Z X G hG
  apply Measurable.of_eval
  intro j
  cases j
  · exact measurable_matrix_mul _ _ measurable_const hm
  · exact measurable_matrix_mul _ _ hW hm

theorem projMap_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : Measurable G) : Measurable (projMap Z X G) := by
  have hm := ExactConditionalCalibrationFO.fitted_residual_measurable Z X G hG
  apply Measurable.of_eval
  intro j
  exact measurable_matrix_mul _ _ measurable_const hm

/-- `A_j R = R` for the paper's mark maps, from `M̂ R = R`
(`residual_fixes_combined`, Lemma `lem:residual-space`), `R R = R` and `A R = R`. -/
theorem markMap_fixes (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ)
    (hG : ∀ q, (G q).PosSemidef)
    (hW : ∀ q, W q * noiseProjection Z X = noiseProjection Z X) :
    ∀ q j, markMap Z X W G q j * noiseProjection Z X = noiseProjection Z X := by
  intro q j
  have hMR : residual X (relativeCovariance Z (G q)) * noiseProjection Z X = noiseProjection Z X :=
    residual_fixes_combined Z X (G q) (hG q)
  cases j
  · show noiseProjection Z X * residual X (relativeCovariance Z (G q)) * noiseProjection Z X =
      noiseProjection Z X
    rw [Matrix.mul_assoc, hMR]
    exact GeneralProjection.residual_matrix_idempotent _
  · show W q * residual X (relativeCovariance Z (G q)) * noiseProjection Z X = noiseProjection Z X
    rw [Matrix.mul_assoc, hMR, hW q]

theorem projMap_fixes (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : ∀ q, (G q).PosSemidef) :
    ∀ q j, projMap Z X G q j * noiseProjection Z X = noiseProjection Z X := by
  intro q j
  show noiseProjection Z X * residual X (relativeCovariance Z (G q)) * noiseProjection Z X =
    noiseProjection Z X
  have hMR : residual X (relativeCovariance Z (G q)) * noiseProjection Z X = noiseProjection Z X :=
    residual_fixes_combined Z X (G q) (hG q)
  rw [Matrix.mul_assoc, hMR]
  exact GeneralProjection.residual_matrix_idempotent _

omit [Fintype ι] [DecidableEq ι] in
theorem colStat_measurable {a : Type*} (a0 : a) (stat : ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ)
    (hstat : Measurable stat) :
    Measurable (fun z : ((ι → ℝ) × ℝ) × (a → ι → ℝ) ↦ stat (z.1, z.2 a0)) :=
  hstat.comp (measurable_fst.prodMk ((measurable_pi_apply a0).comp measurable_snd))

/-! ### All conclusions for a general mark map -/

/-- Helper: every conclusion of Theorem `thm:exact-main` for the minimum-`p`
rule over the columns `C` (conditional kernel, simulation formula, upper bound
conditionally, for the implemented Gaussian draws and unconditionally, lower
bound under the no-ties condition conditionally and unconditionally), for any
measurable mark maps with `A_j R = R`.  Combines
`exact_conditional_calibration_general`, `EP.joint_lower_bound` and
`EP.joint_lower_unconditional`. -/
theorem joint_all {a : Type*} [Fintype a] [Fintype C] [Nonempty C]
    (P : Measure Ω) [IsProbabilityMeasure P]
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
    (∀ q, K q = (standardNormalLaw ι).map
      (fun ξ ↦ jointStat proc stat (q, referenceMarks Z X scale A q ξ))) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B
          (jointStat proc stat (q, referenceMarks Z X scale A q ξ.1),
          fun b ↦ jointStat proc stat (q, referenceMarks Z X scale A q (ξ.2 b))) ≤ α} ≤
            (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 →
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      (∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
        ∀ c, Function.Injective (fun b ↦ V b c)) →
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
          ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
            {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
          {ξ | ScaleRankLaw.pvalue B
            (jointStat proc stat (q, referenceMarks Z X scale A q ξ.1),
            fun b ↦ jointStat proc stat (q, referenceMarks Z X scale A q (ξ.2 b))) ≤ α}) ∧
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      (∀ᵐ q ∂M.fst, ∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
        ∀ c, Function.Injective (fun b ↦ V b c)) →
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
          (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
            ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
          {z | ScaleRankLaw.pvalue B z.2 ≤ α}) := by
  intro y Q S M K
  obtain ⟨h1, h2, h3, h4, h5⟩ := exact_conditional_calibration_general P Z X hR β σ hσ b ε hmb
    hmε hε hbε scale hs A hmA hA (jointStat proc stat) (jointStat_measurable proc stat hstat)
  exact ⟨h1, h2, h3, h4, h5,
    fun q B α hα0 hα1 ↦ joint_lower_bound Z X scale hs A hmA proc stat hstat q B hα0 hα1,
    fun B α hα0 hα1 ↦ joint_lower_unconditional P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs A
      hmA hA proc stat hstat B hα0 hα1⟩

/-! ### Corollary `cor:joint-main` and Theorem `thm:exact-main` -/

/-- **Corollary `cor:joint-main`** (joint calibration across processes and
scales) for the paper's marks: column `c` evaluates `stat c` (orderings,
weights, grids and scales enter through the summaries `q = (Πy, ‖Ry‖²)`) on the
marks of process `proc c`, `false` = the projected marks `σ̂⁻¹ R M̂ y`, `true` =
the `F` marks `σ̂⁻¹ A M̂ y` with the `H`-measurable whitener `A = W q`, `A R = R`;
all columns of a row share one projected direction and `F` keeps its offset.
Conclusions: the conditional law of the actual column vector is the reference
kernel `K` (the rotation formula), the joint minimum-`p` rule has size at most
`⌊α(B+1)⌋/(B+1)` conditionally (reference kernel and implemented Gaussian
draws) and unconditionally, and at least `max{0, ⌊α(B+1)⌋+1−|C|}/(B+1)` under
the no-ties condition, conditionally and unconditionally.  Combines
`joint_all` (that is, `exact_conditional_calibration_general`,
`EP.joint_lower_bound`, `EP.joint_lower_unconditional`) with `markMap_fixes`
(from `GLSProjections.residual_fixes_combined`). -/
theorem joint_main [Fintype C] [Nonempty C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (hmW : Measurable W)
    (hW : ∀ q, W q * noiseProjection Z X = noiseProjection Z X)
    (proc : C → Bool) (stat : C → ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ)
    (hstat : ∀ c, Measurable (stat c)) :
    let y := fun ω ↦ X *ᵥ β + Z *ᵥ b ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ jointStat (proc) stat (Q ω, fun j ↦ (scale (Q ω))⁻¹ • (markMap Z X W G (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω, S ω))
    let K := referenceKernel Z X scale hs (markMap Z X W G)
      (markMap_measurable Z X W G hmW hmG) (jointStat (proc) stat)
      (jointStat_measurable (proc) stat hstat)
    M.IsCondKernel K ∧
    (∀ q, K q = (standardNormalLaw ι).map
      (fun ξ ↦ jointStat (proc) stat (q, referenceMarks Z X scale (markMap Z X W G) q ξ))) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B
          (jointStat (proc) stat (q, referenceMarks Z X scale (markMap Z X W G) q ξ.1),
          fun b ↦ jointStat (proc) stat (q, referenceMarks Z X scale (markMap Z X W G) q (ξ.2 b))) ≤ α} ≤
            (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 →
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      (∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
        ∀ c, Function.Injective (fun b ↦ V b c)) →
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
          ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
            {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
          {ξ | ScaleRankLaw.pvalue B
            (jointStat (proc) stat (q, referenceMarks Z X scale (markMap Z X W G) q ξ.1),
            fun b ↦ jointStat (proc) stat (q, referenceMarks Z X scale (markMap Z X W G) q (ξ.2 b))) ≤ α}) ∧
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      (∀ᵐ q ∂M.fst, ∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
        ∀ c, Function.Injective (fun b ↦ V b c)) →
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
          (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
            ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
          {z | ScaleRankLaw.pvalue B z.2 ≤ α}) :=
  joint_all P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs (markMap Z X W G)
    (markMap_measurable Z X W G hmW hmG) (markMap_fixes Z X W G hG hW) proc stat hstat

/-- **Theorem `thm:exact-main`, minimum-`p` part**: a fixed process `a0`
(`false` = projected, `true` = `F` with whitener `A`) and `J = |C|` scale
columns `stat c` of the summaries and its marks; the conclusions of
`joint_main` (conditional law, upper bounds conditionally and unconditionally,
lower bounds of Proposition `prop:finite-rank-main` under its no-ties
hypothesis).  Instance of `joint_main` with a constant process map. -/
theorem exact_main_minp [Fintype C] [Nonempty C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (hmW : Measurable W)
    (hW : ∀ q, W q * noiseProjection Z X = noiseProjection Z X)
    (a0 : Bool) (stat : C → ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ)
    (hstat : ∀ c, Measurable (stat c)) :
    let y := fun ω ↦ X *ᵥ β + Z *ᵥ b ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ jointStat (fun _ : C ↦ a0) stat (Q ω, fun j ↦ (scale (Q ω))⁻¹ • (markMap Z X W G (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω, S ω))
    let K := referenceKernel Z X scale hs (markMap Z X W G)
      (markMap_measurable Z X W G hmW hmG) (jointStat (fun _ : C ↦ a0) stat)
      (jointStat_measurable (fun _ : C ↦ a0) stat hstat)
    M.IsCondKernel K ∧
    (∀ q, K q = (standardNormalLaw ι).map
      (fun ξ ↦ jointStat (fun _ : C ↦ a0) stat (q, referenceMarks Z X scale (markMap Z X W G) q ξ))) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B
          (jointStat (fun _ : C ↦ a0) stat (q, referenceMarks Z X scale (markMap Z X W G) q ξ.1),
          fun b ↦ jointStat (fun _ : C ↦ a0) stat (q, referenceMarks Z X scale (markMap Z X W G) q (ξ.2 b))) ≤ α} ≤
            (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 →
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      (∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
        ∀ c, Function.Injective (fun b ↦ V b c)) →
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
          ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
            {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
          {ξ | ScaleRankLaw.pvalue B
            (jointStat (fun _ : C ↦ a0) stat (q, referenceMarks Z X scale (markMap Z X W G) q ξ.1),
            fun b ↦ jointStat (fun _ : C ↦ a0) stat (q, referenceMarks Z X scale (markMap Z X W G) q (ξ.2 b))) ≤ α}) ∧
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      (∀ᵐ q ∂M.fst, ∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
        ∀ c, Function.Injective (fun b ↦ V b c)) →
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
          (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
            ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
          {z | ScaleRankLaw.pvalue B z.2 ≤ α}) :=
  joint_main P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs G hmG hG W hmW hW (fun _ ↦ a0) stat hstat

/-- **Theorem `thm:exact-main`, single-column part**: for a fixed process
`a0` and one column `stat`, the conditional law of the actual statistic is the
reference kernel, the plus-one `p`-value has `P(p̂ ≤ α | H) ≤ ⌊α(B+1)⌋/(B+1)`
with equality when the conditional law of the statistic has no atoms (that is,
when the `B+1` conditionally independent statistics are almost surely
distinct), and the same unconditionally.  Instance of
`exact_conditional_calibration_single` with `markMap_fixes`. -/
theorem exact_main_single
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (W : ((ι → ℝ) × ℝ) → Matrix ι ι ℝ) (hmW : Measurable W)
    (hW : ∀ q, W q * noiseProjection Z X = noiseProjection Z X)
    (a0 : Bool) (stat : ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ) (hstat : Measurable stat) :
    let y := fun ω ↦ X *ᵥ β + Z *ᵥ b ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let T := fun z : ((ι → ℝ) × ℝ) × (Bool → ι → ℝ) ↦ stat (z.1, z.2 a0)
    let S := fun ω ↦ T (Q ω, fun j ↦ (scale (Q ω))⁻¹ • (markMap Z X W G (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω, S ω))
    let K := referenceKernel Z X scale hs (markMap Z X W G) (markMap_measurable Z X W G hmW hmG) T (colStat_measurable a0 stat hstat)
    let pval := fun B : ℕ ↦ fun z : ℝ × (Fin B → ℝ) ↦
      ((1 + (Finset.univ.filter (fun i ↦ z.1 ≤ z.2 i)).card : ℕ) : ℝ) / (B + 1 : ℕ)
    M.IsCondKernel K ∧
    (∀ q, K q = (standardNormalLaw ι).map (fun ξ ↦ T (q, referenceMarks Z X scale (markMap Z X W G) q ξ))) ∧
    (∀ q (B : ℕ) (α : ℝ), 0 ≤ α →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real {z | pval B z ≤ α} ≤
        (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q (B : ℕ) (α : ℝ), 0 ≤ α → α ≤ 1 → NullSingletonClass (K q) →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real {z | pval B z ≤ α} =
        (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α →
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight ℝ).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × ℝ) × (Fin B → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × (ℝ × (Fin B → ℝ)))).real
        {z | pval B z.2 ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α → α ≤ 1 → (∀ᵐ q ∂M.fst, NullSingletonClass (K q)) →
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight ℝ).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × ℝ) × (Fin B → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × (ℝ × (Fin B → ℝ)))).real
        {z | pval B z.2 ≤ α} = (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) :=
  exact_conditional_calibration_single P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs
    (markMap Z X W G) (markMap_measurable Z X W G hmW hmG) (markMap_fixes Z X W G hG hW)
    (fun z ↦ stat (z.1, z.2 a0)) (colStat_measurable a0 stat hstat)

/-! ### The random-effect design `[Z, X]` for Corollary `cor:blind-main` -/

omit [Fintype ι] [DecidableEq ι] in
/-- `col[[Z, X], X] = col[Z, X]`. -/
theorem span_range (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    LinearMap.range (Matrix.toEuclideanLin (Matrix.fromCols (Matrix.fromCols Z X) X)) =
      LinearMap.range (Matrix.toEuclideanLin (Matrix.fromCols Z X)) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 (WithLp.ofLp c ∘ Sum.inl +
      Sum.elim (0 : κ → ℝ) (WithLp.ofLp c ∘ Sum.inr)), ?_⟩
    change WithLp.toLp 2 (Matrix.fromCols Z X *ᵥ
        (WithLp.ofLp c ∘ Sum.inl + Sum.elim (0 : κ → ℝ) (WithLp.ofLp c ∘ Sum.inr))) =
      WithLp.toLp 2 (Matrix.fromCols (Matrix.fromCols Z X) X *ᵥ WithLp.ofLp c)
    congr 1
    rw [Matrix.mulVec_add, Matrix.fromCols_mulVec (Matrix.fromCols Z X) X,
      Matrix.fromCols_mulVec Z X (Sum.elim 0 _)]
    simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  · rintro _ ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 (Sum.elim (WithLp.ofLp c) (0 : p → ℝ)), ?_⟩
    change WithLp.toLp 2 (Matrix.fromCols (Matrix.fromCols Z X) X *ᵥ
        Sum.elim (WithLp.ofLp c) (0 : p → ℝ)) = WithLp.toLp 2 (Matrix.fromCols Z X *ᵥ WithLp.ofLp c)
    congr 1
    rw [Matrix.fromCols_mulVec_sumElim]
    simp

/-- The design `[Z, X]` has the projection `R`, the residual dimension `r` and
the summaries `(Πy, ‖Ry‖²)` of `Z` with the fixed design `X`. -/
theorem span_design (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    noiseProjection (Matrix.fromCols Z X) X = noiseProjection Z X ∧
    noiseDimension (Matrix.fromCols Z X) X = noiseDimension Z X ∧
    summary (Matrix.fromCols Z X) X = summary Z X := by
  have hR : noiseProjection (Matrix.fromCols Z X) X = noiseProjection Z X := by
    simp only [noiseProjection, GeneralProjection.residualMatrix,
      GeneralProjection.residualProjection, span_range]
  refine ⟨hR, ?_, ?_⟩
  · exact congrArg (fun K : Submodule ℝ (EuclideanSpace ℝ ι) ↦ Module.finrank ℝ Kᗮ)
      (span_range Z X)
  · funext y
    simp only [summary, meanProjection, hR]

/-- A fixed matrix `L` with `[Z, X] L x = Π x` for every `x`. -/
theorem span_coefficients (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    ∃ L : Matrix (κ ⊕ p) ι ℝ, ∀ x : ι → ℝ,
      Matrix.fromCols Z X *ᵥ (L *ᵥ x) = x - noiseProjection Z X *ᵥ x := by
  choose a ha using fun i : ι ↦
    ProjectionGeometry.residual_decomposition (Matrix.fromCols Z X) (Pi.single i 1)
  refine ⟨Matrix.of fun k i ↦ a i k, fun x ↦ ?_⟩
  have hcol : Matrix.fromCols Z X * Matrix.of (fun k i ↦ a i k) = 1 - noiseProjection Z X := by
    ext k i
    have h := congrFun (ha i) k
    rw [Matrix.mulVec_single_one] at h
    rw [Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply] at h
    simp only [Matrix.of_apply, h, Matrix.sub_apply, Matrix.one_apply, Pi.single_apply,
      Matrix.col_apply, noiseProjection]
  rw [Matrix.mulVec_mulVec, hcol, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Summary of the reduction: `v = [Z, X] (L v)` almost surely, `L v` is
measurable and independent of `ε`, `r > 0` for the design `[Z, X]`, and the
projected mark map fixes its projection. -/
theorem span_setup (P : Measure Ω) (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hR : 0 < noiseDimension Z X) (v ε : Ω → ι → ℝ) (hmv : Measurable v)
    (hv : ∀ᵐ ω ∂P, ∃ c : κ → ℝ, ∃ d : p → ℝ, v ω = Z *ᵥ c + X *ᵥ d)
    (hvε : IndepFun v ε P) (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : ∀ q, (G q).PosSemidef) :
    ∃ L : Matrix (κ ⊕ p) ι ℝ, (∀ᵐ ω ∂P, Matrix.fromCols Z X *ᵥ (L *ᵥ v ω) = v ω) ∧
      Measurable (fun ω ↦ L *ᵥ v ω) ∧ IndepFun (fun ω ↦ L *ᵥ v ω) ε P ∧
      0 < noiseDimension (Matrix.fromCols Z X) X ∧
      (∀ q j, projMap Z X G q j * noiseProjection (Matrix.fromCols Z X) X =
        noiseProjection (Matrix.fromCols Z X) X) := by
  obtain ⟨L, hL0⟩ := span_coefficients Z X
  obtain ⟨hRR, hdim, -⟩ := span_design Z X
  have hRZ : noiseProjection Z X * Z = 0 := (ProjectionGeometry.augmented_annihilates Z X).1
  have hRX : noiseProjection Z X * X = 0 := (ProjectionGeometry.augmented_annihilates Z X).2
  refine ⟨L, ?_, measurable_mulVec (fun _ ↦ L) v measurable_const hmv,
    hvε.comp (measurable_mulVec (fun _ : ι → ℝ ↦ L) id measurable_const measurable_id)
      measurable_id, by rw [hdim]; exact hR, by rw [hRR]; exact projMap_fixes Z X G hG⟩
  filter_upwards [hv] with ω hω
  obtain ⟨c, d, hcd⟩ := hω
  rw [hL0, hcd, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRZ, hRX,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, sub_zero]

theorem span_reference_marks {a : Type*} (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) :
    referenceMarks (Matrix.fromCols Z X) X scale A = referenceMarks Z X scale A := by
  funext q ξ j
  simp only [referenceMarks, (span_design Z X).1]

theorem span_reference_kernel {a V : Type*} [MeasurableSpace V] (Z : Matrix ι κ ℝ)
    (X : Matrix ι p ℝ) (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → V) (hT : Measurable T) :
    referenceKernel (Matrix.fromCols Z X) X scale hs A hA T hT =
      referenceKernel Z X scale hs A hA T hT := by
  apply Kernel.ext
  intro q
  rw [reference_kernel_apply, reference_kernel_apply, span_reference_marks]

/-- The joint law of the summaries and of any function of them and the response
is the same for `y = Xβ + v + σε` and for `y = Xβ + [Z, X](L v) + σε`. -/
theorem span_map_eq {V : Type*} [MeasurableSpace V] (P : Measure Ω) (Z : Matrix ι κ ℝ)
    (X : Matrix ι p ℝ) (β : p → ℝ) (σ : ℝ) (v ε : Ω → ι → ℝ) (L : Matrix (κ ⊕ p) ι ℝ)
    (hL : ∀ᵐ ω ∂P, Matrix.fromCols Z X *ᵥ (L *ᵥ v ω) = v ω)
    (F : ((ι → ℝ) × ℝ) → (ι → ℝ) → V) :
    P.map (fun ω ↦ (summary Z X (X *ᵥ β + v ω + σ • ε ω),
      F (summary Z X (X *ᵥ β + v ω + σ • ε ω)) (X *ᵥ β + v ω + σ • ε ω))) =
    P.map (fun ω ↦
      (summary (Matrix.fromCols Z X) X (X *ᵥ β + Matrix.fromCols Z X *ᵥ (L *ᵥ v ω) + σ • ε ω),
      F (summary (Matrix.fromCols Z X) X (X *ᵥ β + Matrix.fromCols Z X *ᵥ (L *ᵥ v ω) + σ • ε ω))
        (X *ᵥ β + Matrix.fromCols Z X *ᵥ (L *ᵥ v ω) + σ • ε ω))) := by
  rw [(span_design Z X).2.2]
  apply Measure.map_congr
  filter_upwards [hL] with ω hω
  rw [hω]

/-- **Corollary `cor:blind-main`, minimum-`p` part** (exact validity under
misspecification inside the fitted span): `y = Xβ + v + σε` with
`v ∈ col[X, Z]` almost surely, of arbitrary law, and `ε` standard Gaussian
independent of `v`; any feasible fit `q ↦ (σ̂, Ĝ ⪰ 0)` measurable in the
summaries.  For the projected processes (marks `σ̂⁻¹ R M̂ y`, columns `stat c`)
all conclusions of `joint_main` / `exact_main_minp` hold.  Proof: `joint_all`
applied with the random-effect design `[Z, X]` and random effects `L v`
(`span_coefficients`), transported back with `span_design`,
`span_reference_kernel`, `span_reference_marks` and `span_map_eq`. -/
theorem blind_main [Fintype C] [Nonempty C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (v : Ω → ι → ℝ) (ε : Ω → ι → ℝ)
    (hmv : Measurable v) (hmε : Measurable ε)
    (hv : ∀ᵐ ω ∂P, ∃ c : κ → ℝ, ∃ d : p → ℝ, v ω = Z *ᵥ c + X *ᵥ d)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hvε : IndepFun v ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (stat : C → ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ) (hstat : ∀ c, Measurable (stat c)) :
    let y := fun ω ↦ X *ᵥ β + v ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ jointStat (fun _ : C ↦ ()) stat (Q ω, fun j ↦ (scale (Q ω))⁻¹ • (projMap Z X G (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω, S ω))
    let K := referenceKernel Z X scale hs (projMap Z X G)
      (projMap_measurable Z X G hmG) (jointStat (fun _ : C ↦ ()) stat)
      (jointStat_measurable (fun _ : C ↦ ()) stat hstat)
    M.IsCondKernel K ∧
    (∀ q, K q = (standardNormalLaw ι).map
      (fun ξ ↦ jointStat (fun _ : C ↦ ()) stat (q, referenceMarks Z X scale (projMap Z X G) q ξ))) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B
          (jointStat (fun _ : C ↦ ()) stat (q, referenceMarks Z X scale (projMap Z X G) q ξ.1),
          fun b ↦ jointStat (fun _ : C ↦ ()) stat (q, referenceMarks Z X scale (projMap Z X G) q (ξ.2 b))) ≤ α} ≤
            (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 →
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      (∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
        ∀ c, Function.Injective (fun b ↦ V b c)) →
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
          ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
            {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
          {ξ | ScaleRankLaw.pvalue B
            (jointStat (fun _ : C ↦ ()) stat (q, referenceMarks Z X scale (projMap Z X G) q ξ.1),
            fun b ↦ jointStat (fun _ : C ↦ ()) stat (q, referenceMarks Z X scale (projMap Z X G) q (ξ.2 b))) ≤ α}) ∧
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      (∀ᵐ q ∂M.fst, ∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ K q)),
        ∀ c, Function.Injective (fun b ↦ V b c)) →
      max 0 ((⌊α * (B + 1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B + 1 : ℕ) ≤
        ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight (C → ℝ)).map
          (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (C → ℝ)) × (Fin B → C → ℝ) ≃ᵐ
            ((ι → ℝ) × ℝ) × ((C → ℝ) × (Fin B → C → ℝ)))).real
          {z | ScaleRankLaw.pvalue B z.2 ≤ α}) := by
  intro y Q S M K
  obtain ⟨L, hL, hmb, hbε, hR', hA'⟩ := span_setup P Z X hR v ε hmv hv hvε G hG
  have hK : K = _ := (span_reference_kernel Z X scale hs (projMap Z X G)
    (projMap_measurable Z X G hmG) (jointStat (fun _ : C ↦ ()) stat)
    (jointStat_measurable (fun _ : C ↦ ()) stat hstat)).symm
  have hM : M = _ := span_map_eq P Z X β σ v ε L hL
    (fun q y ↦ jointStat (fun _ : C ↦ ()) stat (q, fun j ↦ (scale q)⁻¹ • (projMap Z X G q j *ᵥ y)))
  rw [hM, hK, ← span_reference_marks Z X scale (projMap Z X G)]
  exact joint_all P (Matrix.fromCols Z X) X hR' β σ hσ (fun ω ↦ L *ᵥ v ω) ε hmb hmε hε hbε
    scale hs (projMap Z X G) (projMap_measurable Z X G hmG) hA' (fun _ : C ↦ ()) stat hstat

/-- **Corollary `cor:blind-main`, single-column part**: in the setting of
`blind_main`, the conclusions of `exact_main_single` for one column of the
projected marks.  Proof: `exact_conditional_calibration_single` with the
random-effect design `[Z, X]`, transported as in `blind_main`. -/
theorem blind_main_single
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (v : Ω → ι → ℝ) (ε : Ω → ι → ℝ)
    (hmv : Measurable v) (hmε : Measurable ε)
    (hv : ∀ᵐ ω ∂P, ∃ c : κ → ℝ, ∃ d : p → ℝ, v ω = Z *ᵥ c + X *ᵥ d)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hvε : IndepFun v ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G) (hG : ∀ q, (G q).PosSemidef)
    (stat : ((ι → ℝ) × ℝ) × (ι → ℝ) → ℝ) (hstat : Measurable stat) :
    let y := fun ω ↦ X *ᵥ β + v ω + σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let T := fun z : ((ι → ℝ) × ℝ) × (Unit → ι → ℝ) ↦ stat (z.1, z.2 ())
    let S := fun ω ↦ T (Q ω, fun j ↦ (scale (Q ω))⁻¹ • (projMap Z X G (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω, S ω))
    let K := referenceKernel Z X scale hs (projMap Z X G) (projMap_measurable Z X G hmG) T (colStat_measurable () stat hstat)
    let pval := fun B : ℕ ↦ fun z : ℝ × (Fin B → ℝ) ↦
      ((1 + (Finset.univ.filter (fun i ↦ z.1 ≤ z.2 i)).card : ℕ) : ℝ) / (B + 1 : ℕ)
    M.IsCondKernel K ∧
    (∀ q, K q = (standardNormalLaw ι).map (fun ξ ↦ T (q, referenceMarks Z X scale (projMap Z X G) q ξ))) ∧
    (∀ q (B : ℕ) (α : ℝ), 0 ≤ α →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real {z | pval B z ≤ α} ≤
        (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ q (B : ℕ) (α : ℝ), 0 ≤ α → α ≤ 1 → NullSingletonClass (K q) →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real {z | pval B z ≤ α} =
        (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α →
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight ℝ).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × ℝ) × (Fin B → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × (ℝ × (Fin B → ℝ)))).real
        {z | pval B z.2 ≤ α} ≤ (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) ∧
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α → α ≤ 1 → (∀ᵐ q ∂M.fst, NullSingletonClass (K q)) →
      ((M ⊗ₘ (VectorReferenceKernel.rows K B).prodMkRight ℝ).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × ℝ) × (Fin B → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × (ℝ × (Fin B → ℝ)))).real
        {z | pval B z.2 ≤ α} = (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ)) := by
  intro y Q T S M K pval
  obtain ⟨L, hL, hmb, hbε, hR', hA'⟩ := span_setup P Z X hR v ε hmv hv hvε G hG
  have hK : K = _ := (span_reference_kernel Z X scale hs (projMap Z X G)
    (projMap_measurable Z X G hmG) T (colStat_measurable () stat hstat)).symm
  have hM : M = _ := span_map_eq P Z X β σ v ε L hL
    (fun q y ↦ T (q, fun j ↦ (scale q)⁻¹ • (projMap Z X G q j *ᵥ y)))
  rw [hM, hK, ← span_reference_marks Z X scale (projMap Z X G)]
  exact exact_conditional_calibration_single P (Matrix.fromCols Z X) X hR' β σ hσ
    (fun ω ↦ L *ᵥ v ω) ε hmb hmε hε hbε scale hs (projMap Z X G) (projMap_measurable Z X G hmG)
    hA' T (colStat_measurable () stat hstat)

end ExactInstances
end EP

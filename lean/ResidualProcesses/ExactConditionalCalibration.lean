import ResidualProcesses.SphericalCalibration

/-! Exact conditional calibration for an arbitrary fixed design.

Model `y = Xβ + Zb + σε` with `ε` standard Gaussian independent of `b` (any
law). Write `Π` for the projection onto `col[Z,X]`, `R = I − Π`
(`noiseProjection`), `r = rank R > 0`, and `H = σ{Πy, ‖Ry‖²}` (`summary`).
For any measurable fit `q ↦ (scale q, A q)` of the summaries, with
`A q j R = R` for every diagnostic `j` (true for the actual fitted F and O
matrices and for every structured whitener `W` with `W R = R`), the fitted
primary marks `(scale q)⁻¹ A q j y` have, conditionally on `H = q`, the joint
law of the reference marks

  `c_j + (√q.2/(scale q ‖Rξ‖)) Rξ`,  `c_j = (scale q)⁻¹ A q j q.1`,

with `ξ` standard Gaussian (`√q.2/scale q = ‖Ry‖/σ̂ = d√r` in the paper's
notation). A Monte Carlo calibration generates `B` such reference mark vectors
from independent `ξ_b`, evaluates one measurable statistic vector
`T(q, marks)` (any `H`-measurable orderings, weights and scales enter through
`q`) on the actual and on every reference mark vector, and ranks the actual
value: the `B+1` statistic vectors are conditionally iid given `H`, so the
symmetric minimum-`p` rule over the `J` columns (`ScaleRankLaw.pvalue`; with
one column the ordinary plus-one `p`-value) is conservative at level
`⌊α(B+1)⌋/(B+1)`, conditionally and unconditionally, with arbitrary ties.
No rank growth, trace, nondegeneracy, containment, Gaussian random effects,
global optimum or asymptotics enter. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false

namespace ResidualProcesses
namespace ExactConditionalCalibration

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces ProjectedConditional
  GeneralConditionalMarks SphericalDiagnosticDraw ConditionalParameterMaps
  RandomLMMKernels VectorReferenceKernel DiagnosticDecomposition

variable {ι κ p a J V : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype a]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [MeasurableSpace V]

/-- Reference mark vectors `c_j + d√r·Rξ/‖Rξ‖` for all diagnostics `j` at the
observed summaries `q = (Πy, ‖Ry‖²)`: the fitted offset `c_j = σ̂⁻¹A_jΠy` plus
the observed radius `‖Ry‖/σ̂` times the normalized projected Gaussian draw. -/
noncomputable def referenceMarks (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ)
    (q : (ι → ℝ) × ℝ) (ξ : ι → ℝ) : a → ι → ℝ :=
  fun j ↦ (scale q)⁻¹ • (A q j *ᵥ q.1)+
    (Real.sqrt q.2/(scale q*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖)) •
      (noiseProjection Z X *ᵥ ξ)

omit [Fintype a] in
theorem reference_marks_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A) :
    Measurable (fun v : ((ι → ℝ) × ℝ) × (ι → ℝ) ↦ referenceMarks Z X scale A v.1 v.2) := by
  apply Measurable.of_eval
  intro j
  unfold referenceMarks
  have h1 : Measurable (fun v : ((ι → ℝ) × ℝ) × (ι → ℝ) ↦ A v.1 j *ᵥ v.1.1) :=
    MatrixMeasurability.measurable_mulVec _ _ ((measurable_pi_apply j).comp (hA.comp measurable_fst))
      measurable_fst.fst
  have h2 : Measurable (fun v : ((ι → ℝ) × ℝ) × (ι → ℝ) ↦
      (Real.sqrt v.1.2/(scale v.1*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ v.2)‖)) •
        (noiseProjection Z X *ᵥ v.2)) := by
    have hn : Measurable (fun v : ((ι → ℝ) × ℝ) × (ι → ℝ) ↦
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ v.2)‖) := by fun_prop
    have hv : Measurable (fun v : ((ι → ℝ) × ℝ) × (ι → ℝ) ↦ noiseProjection Z X *ᵥ v.2) := by
      fun_prop
    exact ((Real.continuous_sqrt.measurable.comp measurable_fst.snd).div ((hs.comp measurable_fst).mul hn)).smul hv
  exact ((hs.comp measurable_fst).inv.smul h1).add h2

omit [Fintype a] in
theorem reference_statistic_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → V) (hT : Measurable T) :
    Measurable (fun v : ((ι → ℝ) × ℝ) × (ι → ℝ) ↦ T (v.1,referenceMarks Z X scale A v.1 v.2)) :=
  hT.comp (measurable_fst.prodMk (reference_marks_measurable Z X scale hs A hA))

/-- The Monte Carlo reference kernel: given the summaries `q`, draw `ξ`
standard Gaussian, form the reference marks and evaluate the statistic. The
statistic may take values in any measurable space (`J → ℝ` for the symmetric
minimum-`p` rule over `J` columns, `ℝ` for a single plus-one `p`-value). -/
noncomputable def referenceKernel (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → V) (hT : Measurable T) :
    Kernel ((ι → ℝ) × ℝ) V :=
  parameterMap (Kernel.const ((ι → ℝ) × ℝ) (standardNormalLaw ι))
    (fun v ↦ T (v.1,referenceMarks Z X scale A v.1 v.2))
    (reference_statistic_measurable Z X scale hs A hA T hT)

instance referenceKernel_markov (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → V) (hT : Measurable T) :
    IsMarkovKernel (referenceKernel Z X scale hs A hA T hT) := by
  unfold referenceKernel
  infer_instance

omit [Fintype a] in
/-- The reference kernel is exactly the simulation formula. -/
theorem reference_kernel_apply (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → V) (hT : Measurable T) (q : (ι → ℝ) × ℝ) :
    referenceKernel Z X scale hs A hA T hT q=
      (standardNormalLaw ι).map (fun ξ ↦ T (q,referenceMarks Z X scale A q ξ)) := by
  rw [referenceKernel,parameter_map_apply,Kernel.const_apply]

/-- The simulation kernel is the statistic transform of the proved
conditional primary mark kernel: the reference law is the conditional law. -/
theorem reference_kernel_eq_diagnostic (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → V) (hT : Measurable T) :
    referenceKernel Z X scale hs A hA T hT=
      parameterMap (diagnosticKernel Z X scale hs A hA) T hT := by
  have : IsMarkovKernel (diagnosticKernel Z X scale hs A hA) := by
    unfold diagnosticKernel markKernel
    infer_instance
  apply Kernel.ext
  intro q
  rw [reference_kernel_apply,parameter_map_apply,diagnostic_kernel_gaussian]
  have hm : Measurable (fun z : a → ι → ℝ ↦ T (q,z)) :=
    hT.comp (measurable_const.prodMk measurable_id)
  have ht : Measurable (fun ξ : ι → ℝ ↦
      (Real.sqrt q.2/(scale q*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖)) •
        (noiseProjection Z X *ᵥ ξ)) := by fun_prop
  have hd : Measurable (fun ξ : ι → ℝ ↦ fun j ↦ (scale q)⁻¹ • (A q j *ᵥ q.1)+
      (Real.sqrt q.2/(scale q*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖)) •
        (noiseProjection Z X *ᵥ ξ)) :=
    (offset_transform_measurable scale hs A hA).comp (measurable_const.prodMk ht)
  rw [Measure.map_map hm hd]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional law of the actual primary statistic vector given the
summaries, for an arbitrary fixed design: it is the Monte Carlo reference
kernel. The only requirement on the fitted diagnostic matrices is `A q j R = R`. -/
theorem actual_statistic_conditional_kernel
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hmA : Measurable A)
    (hA : ∀ q j, A q j*noiseProjection Z X=noiseProjection Z X)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → V) (hT : Measurable T) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    (P.map (fun ω ↦ (summary Z X (y ω),T (summary Z X (y ω),
      fun j ↦ (scale (summary Z X (y ω)))⁻¹ •
        (A (summary Z X (y ω)) j *ᵥ y ω))))).IsCondKernel
      (referenceKernel Z X scale hs A hmA T hT) := by
  intro y
  have : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  let U := fun ω ↦ (summary Z X (y ω),
    fun j ↦ (scale (summary Z X (y ω)))⁻¹ • (A (summary Z X (y ω)) j *ᵥ y ω))
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hQ : Measurable (fun ω ↦ summary Z X (y ω)) := (summary_measurable Z X).comp hy
  have hU : Measurable U := by
    apply hQ.prodMk
    apply Measurable.of_eval
    intro j
    exact (hs.comp hQ).inv.smul (MatrixMeasurability.measurable_mulVec _ _
      ((measurable_pi_apply j).comp (hmA.comp hQ)) hy)
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hU MeasurableSet.univ]; simp⟩
  have : IsMarkovKernel (diagnosticKernel Z X scale hs A hmA) := by
    unfold diagnosticKernel markKernel
    infer_instance
  have hk : (P.map U).IsCondKernel (diagnosticKernel Z X scale hs A hmA) :=
    actual_diagnostic_conditional_kernel P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs A hmA hA
  have ht := conditional_parameter_transform (P.map U) (diagnosticKernel Z X scale hs A hmA) hk T hT
  rw [Measure.map_map (measurable_fst.prodMk hT) hU] at ht
  rw [reference_kernel_eq_diagnostic]
  exact ht

/-- Exact conditional calibration for an arbitrary fixed design and any
measurable statistic vector of the fitted marks and the summaries.

(1) The actual statistic vector `S` has conditional law `K` given the
summaries `Q`; (2) `K q` is the explicit Gaussian simulation formula;
(3) conditionally on `Q = q`, the symmetric minimum-`p` rank rule applied to
`S` and `B` iid reference vectors is conservative at `⌊α(B+1)⌋/(B+1)`;
(4) the same for the implemented experiment with `B+1` independent Gaussian
draws; (5) the unconditional experiment (the original sample joined with `B`
reference rows drawn from `K` at the observed summaries) is conservative.
All ties are allowed. -/
theorem exact_conditional_calibration_general [Fintype J] [Nonempty J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hmA : Measurable A)
    (hA : ∀ q j, A q j*noiseProjection Z X=noiseProjection Z X)
    (T : ((ι → ℝ) × ℝ) × (a → ι → ℝ) → J → ℝ) (hT : Measurable T) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let S := fun ω ↦ T (Q ω,fun j ↦ (scale (Q ω))⁻¹ • (A (Q ω) j *ᵥ y ω))
    let M := P.map (fun ω ↦ (Q ω,S ω))
    let K := referenceKernel Z X scale hs A hmA T hT
    M.IsCondKernel K ∧
    (∀ q, K q=(standardNormalLaw ι).map (fun ξ ↦ T (q,referenceMarks Z X scale A q ξ))) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((K q).prod (Measure.pi (fun _ : Fin B ↦ K q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ q B α, 0 ≤ α → α ≤ 1 →
      ((standardNormalLaw ι).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι))).real
        {ξ | ScaleRankLaw.pvalue B (T (q,referenceMarks Z X scale A q ξ.1),
          fun b ↦ T (q,referenceMarks Z X scale A q (ξ.2 b))) ≤ α} ≤
            (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) ∧
    (∀ B α, 0 ≤ α → α ≤ 1 →
      ((M ⊗ₘ (rows K B).prodMkRight (J → ℝ)).map
        (MeasurableEquiv.prodAssoc : (((ι → ℝ) × ℝ) × (J → ℝ)) × (Fin B → J → ℝ) ≃ᵐ
          ((ι → ℝ) × ℝ) × ((J → ℝ) × (Fin B → J → ℝ)))).real
        {z | ScaleRankLaw.pvalue B z.2 ≤ α} ≤ (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)) := by
  intro y Q S M K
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
  refine ⟨hkernel,fun q ↦ reference_kernel_apply Z X scale hs A hmA T hT q,?_,?_,?_⟩
  · intro q B α hα hα1
    exact SphericalRankCalibration.pvalue_conservative (K q) B α hα hα1
  · intro q B α hα hα1
    have hf : Measurable (fun ξ : ι → ℝ ↦ T (q,referenceMarks Z X scale A q ξ)) :=
      (reference_statistic_measurable Z X scale hs A hmA T hT).comp
        (measurable_const.prodMk measurable_id)
    have hl := ScaleRankLaw.product_draw_law (standardNormalLaw ι) _ _ hf hf B
    rw [hl.measureReal_eq (p := fun z ↦ ScaleRankLaw.pvalue B z ≤ α)
      (measurableSet_le (ScaleRankLaw.pvalue_measurable B) measurable_const),
      ← reference_kernel_apply Z X scale hs A hmA T hT q]
    exact SphericalRankCalibration.pvalue_conservative (K q) B α hα hα1
  · intro B α hα hα1
    rw [original_joint_with_references M K K hkernel B]
    exact SphericalRankCalibration.unconditional_conservative M.fst K B α hα hα1

end ExactConditionalCalibration
end ResidualProcesses

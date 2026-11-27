import ResidualProcesses.WorkingNoiseConsistency
import ResidualProcesses.OrthogonalFixedCalibration

/-! Corollary `cor:internal-blindness`: projected O diagnostics are calibrated
(and hence blind) under any distribution of the random-design component inside
the fitted random-design space, provided the working covariance family contains a
candidate satisfying (WC). The fixed design is contained in the random-design span
or splits orthogonally (`cor:orthogonal-fixed`); (PN) is the only grid condition. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace InternalBlindness

open GeneralProjection ProjectedLikelihood LikelihoodSummaries GaussianSubspaces MLPrediction
  ProjectedStatisticKernel RandomLMMKernels LikelihoodPrediction MLREMLGeneralCalibration
  OrthogonalFixedCalibration DiagnosticDecomposition DiagnosticCovariance

set_option maxHeartbeats 1600000 in
/-- Corollary `cor:internal-blindness`. The random-design component `Z b` may have
any distribution violating the fitted covariance restrictions (it is only required
to be square integrable and independent of the Gaussian errors); calibration of
the actual O tests follows from (WC), the orthogonal/contained fixed design and (PN). -/
theorem internal_O_blindness {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    {p₁ p₂ : Type*} [Fintype p₁] [Fintype p₂] [DecidableEq p₁] [DecidableEq p₂]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (H : (n : ℕ) → Matrix (Fin (q n)) p₁ ℝ) (XW : (n : ℕ) → Matrix (Fin (N n)) p₂ ℝ)
    (T : ℕ → Matrix (p₁ ⊕ p₂) (Fin p) ℝ) (T' : ℕ → Matrix (Fin p) (p₁ ⊕ p₂) ℝ)
    (hTT' : ∀ n, T n*T' n=1) (hT'T : ∀ n, T' n*T n=1)
    (hsplit : ∀ n, X n=Matrix.fromCols (Z n*H n) (XW n)*T n)
    (hZW : ∀ n, (Z n).transpose*XW n=0)
    (hX : ∀ n, Function.Injective (X n).mulVec)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(N n : ℝ)) atTop (𝓝 0))
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (b : (n : ℕ) → Ω → Fin (q n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hv : ∀ n i, MemLp (fun ω ↦ (Z n *ᵥ b n ω) i) 2 (P n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (Gs : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ) (hGs : ∀ n, (Gs n).PosSemidef)
    (hlogdet : Tendsto (fun n ↦
      Real.log (1+(σ^2)⁻¹ • (Z n*Gs n*(Z n).transpose)).det/(N n : ℝ)) atTop (𝓝 0))
    (hquad : Tendsto (fun n ↦
      (∫ ω, (Z n *ᵥ b n ω) ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ (Z n *ᵥ b n ω)) ∂P n)/(N n : ℝ))
      atTop (𝓝 0))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (hcand : ∀ n, (⟨(σ^2,Gs n),sq_pos_of_pos hσ,hGs n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ) (restricted : Bool)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(N n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ objective restricted (Z n) (X n)
        (X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω) θ.val) (fit n ω) (δ n ω))
    (select : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → F n)
    (hselect : ∀ n, Measurable (select n))
    (hselection : ∀ n ω, fit n ω=select n (summary (Z n) (X n)
      (X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω)))
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v c j i, 0 ≤ w n v c j i ∧ w n v c j i ≤ 1)
    (ho : ∀ n v c j l, (∀ i, w n v c j i ≤ w n v c l i) ∨ (∀ i, w n v c l i ≤ w n v c j i))
    (useCvM : Bool) :
    let y := fun n ω ↦ X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω
    let Q := fun n ω ↦ summary (Z n) (X n) (y n ω)
    let θ := fun n v ↦ (select n v).val
    let hθ : ∀ n, Measurable (θ n) := fun n ↦ measurable_subtype_coe.comp (hselect n)
    let t := fun n v ↦ (θ n v).val.1
    let ht : ∀ n, Measurable (t n) := fun n ↦ (measurable_subtype_coe.comp (hθ n)).fst
    let G := fun n v ↦ (t n v)⁻¹ • (θ n v).val.2
    let hmG : ∀ n, Measurable (G n) := fun n ↦ (ht n).inv.smul ((measurable_subtype_coe.comp (hθ n)).snd)
    let A := fun n v ↦ GeneralConditionalMarks.fittedDiagnostics (Z n) (X n) (G n) v false
    let hmA : ∀ n, Measurable (A n) := fun n ↦ (measurable_pi_apply false).comp
      (GeneralConditionalMarks.fitted_diagnostics_measurable (Z n) (X n) (G n) (hmG n))
    let D := fun n v ↦ SecondaryDiagnosticLaw.fittedSecondary (Z n) (X n) (G n) v false
    let hmD : ∀ n, Measurable (D n) := fun n ↦ (measurable_pi_apply false).comp
      (SecondaryDiagnosticLaw.fitted_secondary_measurable (Z n) (X n) (G n) (hmG n))
    let μ := fun n ↦ GeneralScaleKernel.primaryKernel useCvM (Z n) (X n) (t n) (ht n) (A n) (hmA n) (w n) (hw n)
    let ρ := fun n ↦ GeneralScaleKernel.referenceKernel useCvM (D n) (hmD n) (w n) (hw n)
    (∀ c γ, 0 < γ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Z n) (X n)) (w n (Q n ω) c) a}<ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (A n (Q n ω) *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro y Q θ hθ t ht G hmG A hmA D hmD μ ρ hPN
  -- Noise consistency from the working-covariance lemma.
  have hnoise := (WorkingNoiseConsistency.working_noise P N q p Z X β Gs σ hσ hGs hX hN hNlim hq
    (fun n ω ↦ Z n *ᵥ b n ω) ε hv (fun n ω ↦ ⟨b n ω,rfl⟩) (fun n ↦ (hε n).identDistrib HasLaw.id)
    hlogdet hquad F hcand fit δ restricted hδ hfit).1
  have hfitθ n ω : (fit n ω).val=θ n (Q n ω) := congrArg Subtype.val (hselection n ω)
  have htcons : Converges P (fun n ω ↦ t n (Q n ω)) (σ^2) := by simpa only [hfitθ] using hnoise
  have hGfit n v : (G n v).PosSemidef :=
    (θ n v).property.2.smul (inv_nonneg.mpr (θ n v).property.1.le)
  have hXs n : Function.Injective (Matrix.fromCols (Z n*H n) (XW n)).mulVec := by
    have he : Matrix.fromCols (Z n*H n) (XW n)=X n*T' n := by
      rw [hsplit n,Matrix.mul_assoc,hTT' n,Matrix.mul_one]
    rw [he]
    exact DesignReparametrization.reparam_injective (X n) (T' n) (T n) (hTT' n) (hX n)
  have hA n v : A n v=noiseProjection (Z n) (X n) := by
    change GeneralConditionalMarks.fittedDiagnostics (Z n) (X n) (G n) v false=_
    rw [hsplit n,DesignReparametrization.fittedDiagnostics_reparam (Z n) _ (T n) (T' n)
      (hTT' n) (hT'T n) (hXs n) (G n) (hGfit n) v false,
      DesignReparametrization.noise_reparam (Z n) _ (T n) (T' n) (hTT' n)]
    exact O_eq_noise (Z n) (H n) (XW n) (hZW n) (hXs n) (G n v) (hGfit n v)
  have hD n v : D n v=noiseProjection (Z n) (X n) := by
    change SecondaryDiagnosticLaw.fittedSecondary (Z n) (X n) (G n) v false=_
    rw [hsplit n,DesignReparametrization.fittedSecondary_reparam (Z n) _ (T n) (T' n)
      (hTT' n) (hT'T n) (hXs n) (G n) (hGfit n) v false,
      DesignReparametrization.noise_reparam (Z n) _ (T n) (T' n) (hTT' n)]
    exact O_secondary_eq_noise (Z n) (H n) (XW n) (hZW n) (hXs n) (G n v) (hGfit n v)
  have hRsym n := residual_matrix_symmetric (Matrix.fromCols (Z n) (X n))
  have hRidem n := residual_matrix_idempotent (Matrix.fromCols (Z n) (X n))
  have hAR n v : A n v*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n) := by
    rw [hA n v,noiseProjection,hRidem n]
  have hDR n v : D n v*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n) := by
    rw [hD n v,noiseProjection,hRidem n]
  have hDD n v : D n v*(D n v).transpose ≤ 1 := by
    rw [hD n v,noiseProjection,hRsym n,hRidem n]
    exact orthogonal_projection_le_one _ (hRsym n) (hRidem n)
  have hoff : ∀ c : J, ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {ω | r < ‖fun l ↦
      (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖})
      atTop (𝓝 0) := by
    intro c r hr
    have hz n ω : GeneralScaleKernel.offset (t n) (A n) (Q n ω)=0 := by
      rw [GeneralScaleKernel.offset,hA n]
      change (Real.sqrt (t n (Q n ω)))⁻¹ • (noiseProjection (Z n) (X n) *ᵥ
        (meanProjection (Z n) (X n) *ᵥ y n ω))=0
      rw [Matrix.mulVec_mulVec,meanProjection,Matrix.mul_sub,Matrix.mul_one,noiseProjection,
        residual_matrix_idempotent,sub_self,Matrix.zero_mulVec,smul_zero]
    have he n : {ω | r < ‖fun l ↦ (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ
        GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖}=∅ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_lt]
      rw [hz n ω]
      simp only [dotProduct_zero,mul_zero]
      have h0 : (fun _ : Fin (N n) ↦ (0 : ℝ))=0 := rfl
      rw [h0,norm_zero]
      exact hr.le
    simp only [he,measure_empty,tendsto_const_nhds]
  have hvar : ∀ c : J, ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω | ∃ l,
      a < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-noiseProjection (Z n) (X n))
        *ᵥ w n (Q n ω) c l))/(N n : ℝ)}) atTop (𝓝 0) := by
    intro c a ha
    have hzero n v : D n v*(D n v).transpose-noiseProjection (Z n) (X n)=0 := by
      rw [hD n v,noiseProjection,hRsym n,hRidem n,sub_self]
    have he n : {ω | ∃ l, a < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-
        noiseProjection (Z n) (X n)) *ᵥ w n (Q n ω) c l))/(N n : ℝ)}=∅ := by
      ext ω
      simp only [hzero,Matrix.zero_mulVec,dotProduct_zero,zero_div,Set.mem_setOf_eq,
        Set.mem_empty_iff_false,iff_false,not_exists,not_lt]
      exact fun _ ↦ ha.le
    simp only [he,measure_empty,tendsto_const_nhds]
  exact GeneralScaleCalibration.general_scale_calibration P N q p hN hNlim Z X hR hq β σ hσ b ε
    hmb hmε hε hbε t ht A D hmA hmD hAR hDR hDD w hw hw01 ho useCvM htcons hoff hvar hPN

end InternalBlindness
end ResidualProcesses

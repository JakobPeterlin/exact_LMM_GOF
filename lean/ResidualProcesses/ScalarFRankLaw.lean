import ResidualProcesses.OmittedSlopeFRankLaw

/-! Design-independent scalar F rank law for the repeated three-profile
fixed design with any balanced crossed (or one-level) random-intercept
working fit. The response vector is arbitrary: no sampling law is used
beyond an almost surely nonzero fitted slope and measurability. Column
smoothing scales and indicator flags may depend on the data, which covers
the implemented relative scales and their indicator fallback. -/
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped MatrixOrder
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFRankLaw
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeContrast OmittedSlopeFRanks
open OmittedSlopeFRankLaw RandomLMMKernels DataDrivenRanks FiniteRankCalibration
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

/-- Actual fitted GLS coefficients (intercept, slope) at a working fit. -/
noncomputable def coefficients (m : L → ℕ) (s : ℕ) (t : ℝ) (lam : L → ℝ)
    (y : Obs m (3*s) → ℝ) : Unit ⊕ Unit → ℝ :=
  GLSProjections.estimator (BalancedFixedSpace.design (within m (3*s) (profile s)))
    (BalancedCrossedLikelihood.covariance m (3*s) t lam) *ᵥ y

/-- Pointwise: whenever the fitted slope is nonzero and all retained scales
are positive, the actual fitted F scale-selection rank is the rank of the
normalized contrast among the normalized reference contrasts. -/
theorem rank_identity {J : Type*} [Fintype J] [Nonempty J]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r)
    (useCvM : Bool) (useIndicator : J → Bool) (scale : J → ℝ) (hscale : ∀ j, 0 < scale j)
    (y : Obs m (3*s) → ℝ) (hslope : coefficients m s t lam y (Sum.inr ())≠0)
    (B : ℕ) (ξ : Fin B → Obs m (3*s) → ℝ) :
    fittedRank m s t lam useCvM useIndicator scale y B ξ=
      rank (fun b : Fin (B+1) ↦ -|(Fin.cons (contrast m s t y)
        (fun b : Fin B ↦ reference m s (ξ b)) : Fin (B+1) → ℝ) b|) 0 := by
  unfold coefficients at hslope
  unfold fittedRank
  dsimp only
  rw [scalar_rank m hm s hs l t ht lam hlam useCvM useIndicator scale hscale _ _ hslope]
  congr 1
  funext b
  refine Fin.cases ?_ (fun i ↦ ?_) b
  · rfl
  · simp only [Fin.cons_succ]
    rw [reference_scalar m hm s hs l t ht lam hlam]
    rfl

/-- Almost-sure version with data-dependent scales and indicator flags.
Positivity of the scales is needed only almost surely. -/
theorem rank_ae {J : Type*} [Fintype J] [Nonempty J] (P : Measure Ω)
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (y : Ω → Obs m (3*s) → ℝ) (fitt : Ω → ℝ) (fitL : Ω → L → ℝ)
    (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω r, fitt ω ≤ fitL ω r)
    (hslope : ∀ᵐ ω ∂P, coefficients m s (fitt ω) (fitL ω) (y ω) (Sum.inr ())≠0)
    (useCvM : Bool) (useIndicator : Ω → J → Bool) (scale : Ω → J → ℝ)
    (hscale : ∀ᵐ ω ∂P, ∀ j, 0 < scale ω j) :
    ∀ᵐ ω ∂P, ∀ (B : ℕ) (ξ : Fin B → Obs m (3*s) → ℝ),
      fittedRank m s (fitt ω) (fitL ω) useCvM (useIndicator ω) (scale ω) (y ω) B ξ=
      rank (fun b : Fin (B+1) ↦ -|(Fin.cons (contrast m s (fitt ω) (y ω))
        (fun b : Fin B ↦ reference m s (ξ b)) : Fin (B+1) → ℝ) b|) 0 := by
  filter_upwards [hslope,hscale] with ω hω hsc
  intro B ξ
  exact rank_identity m hm s hs l (fitt ω) (hft ω) (fitL ω) (hfeasible ω) useCvM
    (useIndicator ω) (scale ω) hsc (y ω) hω B ξ

/-- The reference contrast of a fresh standard Gaussian observation vector
is an absolute standard normal variable. -/
theorem reference_law (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L) :
    HasLaw (fun z ↦ |reference m s z|) ((gaussianReal 0 1).map abs)
      (standardNormalLaw (Obs m (3*s))) :=
  HasLaw.comp (hasLaw_map measurable_abs.aemeasurable)
    (OmittedSlopeFAssembly.standard_reference m hm s hs l)

theorem reference_measurable (m : L → ℕ) (s : ℕ) : Measurable (reference m s) := by
  change Measurable (fun z : Obs m (3*s) → ℝ ↦ ((quadratic m s).transpose *ᵥ z) ()/
    Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))
  fun_prop

/-- Exact finite-B rejection probability of the actual fitted F test, for an
arbitrary response vector, as the scalar rank experiment. -/
theorem probability {J : Type*} [Fintype J] [Nonempty J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (y : Ω → Obs m (3*s) → ℝ) (hy : AEMeasurable y P)
    (fitt : Ω → ℝ) (hmfit : Measurable fitt) (fitL : Ω → L → ℝ)
    (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω r, fitt ω ≤ fitL ω r)
    (hslope : ∀ᵐ ω ∂P, coefficients m s (fitt ω) (fitL ω) (y ω) (Sum.inr ())≠0)
    (useCvM : Bool) (useIndicator : Ω → J → Bool) (scale : Ω → J → ℝ)
    (hscale : ∀ᵐ ω ∂P, ∀ j, 0 < scale ω j)
    (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs m (3*s))))).real
      {z | fittedRank m s (fitt z.1) (fitL z.1) useCvM (useIndicator z.1) (scale z.1)
        (y z.1) B z.2 ≤ k}=
    ((P.map (fun ω ↦ |contrast m s (fitt ω) (y ω)|)).prod
      (Measure.pi (fun _ : Fin B ↦ (gaussianReal 0 1).map abs))).real
      (SingleRankReplacement.rejection B k) := by
  have hmX : AEMeasurable (fun ω ↦ |contrast m s (fitt ω) (y ω)|) P := by
    dsimp [contrast]
    fun_prop
  let X := hmX.mk (fun ω ↦ |contrast m s (fitt ω) (y ω)|)
  have hX : Measurable X := hmX.measurable_mk
  have hXe : (fun ω ↦ |contrast m s (fitt ω) (y ω)|)=ᵐ[P] X := hmX.ae_eq_mk
  have hmap : P.map X=P.map (fun ω ↦ |contrast m s (fitt ω) (y ω)|) := Measure.map_congr hXe.symm
  have hr := rank_ae P m hm s hs l y fitt fitL hft hfeasible hslope useCvM useIndicator scale hscale
  have hpr : Measure.QuasiMeasurePreserving
      (Prod.fst : Ω × (Fin B → Obs m (3*s) → ℝ) → Ω)
      (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs m (3*s))))) P :=
    Measure.quasiMeasurePreserving_fst
  have hrprod := hpr.ae hr
  have hxp := hpr.ae hXe
  have he : {z | fittedRank m s (fitt z.1) (fitL z.1) useCvM (useIndicator z.1) (scale z.1)
      (y z.1) B z.2 ≤ k}=ᵐ[P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs m (3*s))))]
      {z | rank (fun b : Fin (B+1) ↦ -((Fin.cons (X z.1)
        (fun i ↦ |reference m s (z.2 i)|) : Fin (B+1) → ℝ) b)) 0 ≤ k} := by
    filter_upwards [hrprod,hxp] with z hz hx
    specialize hz B z.2
    rw [hz]
    have hf : (fun b : Fin (B+1) ↦ -|(Fin.cons (contrast m s (fitt z.1) (y z.1))
        (fun b : Fin B ↦ reference m s (z.2 b)) : Fin (B+1) → ℝ) b|)=
        (fun b : Fin (B+1) ↦ -((Fin.cons (X z.1)
        (fun i ↦ |reference m s (z.2 i)|) : Fin (B+1) → ℝ) b)) := by
      funext b
      refine Fin.cases ?_ (fun i ↦ ?_) b
      · simp only [Fin.cons_zero]
        exact congrArg Neg.neg hx
      · simp only [Fin.cons_succ]
    rw [hf]
  rw [Measure.real,measure_congr he,← Measure.real]
  have hh := ScalarReferenceLaw.rank_probability P (standardNormalLaw (Obs m (3*s))) X
    (fun z ↦ |reference m s z|) hX (reference_measurable m s).abs _
    (reference_law m hm s hs l) B k hk hkB
  rwa [hmap] at hh

/-- The rank of the plus-one primary is at least one, so the test with a
zero cutoff never rejects. -/
theorem fittedRank_pos {J : Type*} [Fintype J] [Nonempty J]
    (m : L → ℕ) (s : ℕ) (t : ℝ) (lam : L → ℝ) (useCvM : Bool)
    (useIndicator : J → Bool) (scale : J → ℝ) (y : Obs m (3*s) → ℝ)
    (B : ℕ) (ξ : Fin B → Obs m (3*s) → ℝ) :
    0 < fittedRank m s t lam useCvM useIndicator scale y B ξ := by
  unfold fittedRank
  dsimp only
  unfold DataDrivenRanks.rank
  apply Finset.card_pos.mpr
  exact ⟨0,by simp⟩

theorem zero_cutoff {J : Type*} [Fintype J] [Nonempty J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (s : ℕ) (y : Ω → Obs m (3*s) → ℝ)
    (fitt : Ω → ℝ) (fitL : Ω → L → ℝ)
    (useCvM : Bool) (useIndicator : Ω → J → Bool) (scale : Ω → J → ℝ) (B : ℕ) :
    (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs m (3*s))))).real
      {z | fittedRank m s (fitt z.1) (fitL z.1) useCvM (useIndicator z.1) (scale z.1)
        (y z.1) B z.2 ≤ 0}=0 := by
  have he : {z : Ω × (Fin B → Obs m (3*s) → ℝ) | fittedRank m s (fitt z.1) (fitL z.1) useCvM
      (useIndicator z.1) (scale z.1) (y z.1) B z.2 ≤ 0}=∅ := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_le]
    exact fittedRank_pos _ _ _ _ _ _ _ _ _ _
  rw [he]
  simp

end ScalarFRankLaw
end ResidualProcesses

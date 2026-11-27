import ResidualProcesses.OmittedSlopeFAssembly
import ResidualProcesses.ScalarReferenceLaw

/-! Native omitted-slope F rank probabilities on the original data sample
augmented with independent standard Gaussian observation-vector draws. -/
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 40000
namespace ResidualProcesses
namespace OmittedSlopeFRankLaw
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry OmittedSlopeContrast
open GaussianMatrixTransforms OmittedSlopeFRanks RandomLMMKernels DataDrivenRanks FiniteRankCalibration
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

noncomputable def contrast (m : L → ℕ) (s : ℕ) (t : ℝ) (y : Obs m (3*s) → ℝ) : ℝ :=
  ((quadratic m s).transpose *ᵥ y) ()/(Real.sqrt t*Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))

noncomputable def reference (m : L → ℕ) (s : ℕ) (z : Obs m (3*s) → ℝ) : ℝ :=
  ((quadratic m s).transpose *ᵥ z) ()/Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ))

noncomputable def fittedRank {J : Type*} [Fintype J] [Nonempty J]
    (m : L → ℕ) (s : ℕ) (t : ℝ) (lam : L → ℝ) (useCvM : Bool)
    (useIndicator : J → Bool) (scale : J → ℝ) (y : Obs m (3*s) → ℝ)
    (B : ℕ) (ξ : Fin B → Obs m (3*s) → ℝ) : ℕ :=
  let bfit := GLSProjections.estimator (BalancedFixedSpace.design (within m (3*s) (profile s)))
    (BalancedCrossedLikelihood.covariance m (3*s) t lam) *ᵥ y
  let rows := Fin.cons y (fun b ↦ CFC.sqrt (BalancedCrossedLikelihood.covariance m (3*s) t lam) *ᵥ ξ b)
  rank (scaleScore (fun b j ↦ FiniteGridStatistics.gridStatistic useCvM
    (gridProcess m s t lam (useIndicator j) (scale j) (bfit (Sum.inl ())) (bfit (Sum.inr ())) (rows b)))) 0

/-- Exact native F rejection probability equals its scalar-law experiment.
All reference contrast laws are derived from the actual fresh Gaussian
vectors; actual fitted-zero slopes are discarded only on a proved null set. -/
theorem probability {J : Type*} [Fintype J] [Nonempty J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (ε : Ω → Obs m (3*s) → ℝ) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m (3*s) (profile s) l t u tau)
    (beta : Unit ⊕ Unit → ℝ) (fitt : Ω → ℝ) (hmfit : Measurable fitt) (fitL : Ω → L → ℝ)
    (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω r, fitt ω ≤ fitL ω r)
    (useCvM : Bool) (useIndicator : J → Bool) (scale : Ω → J → ℝ) (hscale : ∀ ω j, 0 < scale ω j)
    (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    let y := fun ω ↦ BalancedFixedSpace.design (within m (3*s) (profile s)) *ᵥ beta+ε ω
    (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs m (3*s))))).real
      {z | fittedRank m s (fitt z.1) (fitL z.1) useCvM useIndicator (scale z.1) (y z.1) B z.2 ≤ k}=
    ((P.map (fun ω ↦ |contrast m s (fitt ω) (y ω)|)).prod
      (Measure.pi (fun _ : Fin B ↦ (gaussianReal 0 1).map abs))).real
      (SingleRankReplacement.rejection B k) := by
  intro y
  have hmref : Measurable (reference m s) := by
    change Measurable (fun z : Obs m (3*s) → ℝ ↦ ((quadratic m s).transpose *ᵥ z) ()/Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))
    fun_prop
  have href : HasLaw (fun z ↦ |reference m s z|) ((gaussianReal 0 1).map abs)
      (standardNormalLaw (Obs m (3*s))) :=
    (HasLaw.comp (hasLaw_map measurable_abs.aemeasurable) (OmittedSlopeFAssembly.standard_reference m hm s hs l))
  have hmy : AEMeasurable y P := (hε.aemeasurable.const_add _)
  have hmX : AEMeasurable (fun ω ↦ |contrast m s (fitt ω) (y ω)|) P := by
    dsimp [contrast]
    fun_prop
  let X := hmX.mk (fun ω ↦ |contrast m s (fitt ω) (y ω)|)
  have hX : Measurable X := hmX.measurable_mk
  have hXe : (fun ω ↦ |contrast m s (fitt ω) (y ω)|)=ᵐ[P] X := hmX.ae_eq_mk
  have hmap : P.map X=P.map (fun ω ↦ |contrast m s (fitt ω) (y ω)|) := Measure.map_congr hXe.symm
  have hr := OmittedSlopeFAssembly.actual_rank_ae P m hm s hs l t ht u tau htau ε hε hmean hcov
    beta fitt fitL hft hfeasible useCvM useIndicator scale hscale
  haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs m (3*s)))) := by infer_instance
  have hpr : Measure.QuasiMeasurePreserving
      (Prod.fst : Ω × (Fin B → Obs m (3*s) → ℝ) → Ω)
      (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs m (3*s))))) P :=
    Measure.quasiMeasurePreserving_fst
  have hrprod := hpr.ae hr
  have hxp := hpr.ae hXe
  have he : {z | fittedRank m s (fitt z.1) (fitL z.1) useCvM useIndicator (scale z.1) (y z.1) B z.2 ≤ k}=ᵐ[
      P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Obs m (3*s))))]
      {z | rank (fun b : Fin (B+1) ↦ -((Fin.cons (X z.1) (fun i ↦ |reference m s (z.2 i)|) : Fin (B+1) → ℝ) b)) 0 ≤ k} := by
    filter_upwards [hrprod,hxp] with z hz hx
    specialize hz B z.2
    change fittedRank m s (fitt z.1) (fitL z.1) useCvM useIndicator (scale z.1) (y z.1) B z.2 = _ at hz
    rw [hz]
    congr 2
    funext b
    refine Fin.cases ?_ (fun i ↦ ?_) b
    · simpa only [Fin.cons_zero,contrast,y] using congrArg Neg.neg hx
    · rfl
  rw [Measure.real,measure_congr he,← Measure.real]
  have hh := ScalarReferenceLaw.rank_probability P (standardNormalLaw (Obs m (3*s))) X
    (fun z ↦ |reference m s z|) hX hmref.abs _ href B k hk hkB
  rwa [hmap] at hh
end OmittedSlopeFRankLaw
end ResidualProcesses

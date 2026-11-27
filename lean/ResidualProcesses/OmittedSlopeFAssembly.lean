import ResidualProcesses.OmittedSlopeFRanks
import ResidualProcesses.OmittedSlopeFittedSlope
import ResidualProcesses.GaussianProjectedDirections

/-! Original-model finite-array F rank assembly. Every feasible fitted
covariance, actual GLS coefficient, observed grid and appended Gaussian
reference is used explicitly. Asymptotic variance-ratio limits are separate. -/
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ResidualProcesses
namespace OmittedSlopeFAssembly
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry OmittedSlopeContrast
open GaussianMatrixTransforms OmittedSlopeFRanks RandomLMMKernels
open DataDrivenRanks FiniteRankCalibration
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

/-- A fresh standard-Gaussian observation vector supplies exactly the scalar
standard-normal reference claimed by the finite-array F reduction. -/
theorem standard_reference (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L) :
    HasLaw (fun z : Obs m (3*s) → ℝ ↦ ((quadratic m s).transpose *ᵥ z) ()/
      Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))
      (gaussianReal 0 1) (standardNormalLaw (Obs m (3*s))) := by
  have hg : HasGaussianLaw (fun z : Obs m (3*s) → ℝ ↦ z) (standardNormalLaw (Obs m (3*s))) :=
    iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw)
      (standard_normal_independent (Obs m (3*s)))
  have hmz i : (∫ z : Obs m (3*s) → ℝ, z i ∂standardNormalLaw (Obs m (3*s)))=0 := by
    have hh := (standard_normal_coordinate_law i).integral_eq
    simpa using hh
  have hc : covarianceMatrix (fun z : Obs m (3*s) → ℝ ↦ z) (standardNormalLaw (Obs m (3*s)))=
      trueCovariance m (3*s) (profile s) l 1 (fun _ ↦ 0) 0 := by
    rw [GaussianProjectedDirections.normal_covariance]
    simp [trueCovariance,BalancedIncidenceProjection.covariance]
  have hl := normalized_numerator_law (standardNormalLaw (Obs m (3*s))) m hm s hs l 1
    (by norm_num) (fun _ ↦ 0) 0 (fun z ↦ z) hg hmz hc 0
  simpa only [Matrix.mulVec_zero,zero_add,Real.toNNReal_one] using hl

/-- On the original Gaussian model, the actual fitted F scale-selection
rank is almost surely the rank of its single normalized contrast among
normalized standard-Gaussian contrast references. No true-slope nonzero
condition is imposed; the exceptional fitted-zero event is proved null. -/
theorem actual_rank_ae {J : Type*} [Fintype J] [Nonempty J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (ε : Ω → Obs m (3*s) → ℝ) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m (3*s) (profile s) l t u tau)
    (beta : Unit ⊕ Unit → ℝ) (fitt : Ω → ℝ) (fitL : Ω → L → ℝ)
    (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω r, fitt ω ≤ fitL ω r)
    (useCvM : Bool) (useIndicator : J → Bool) (scale : Ω → J → ℝ) (hscale : ∀ ω j, 0 < scale ω j) :
    let y := fun ω ↦ BalancedFixedSpace.design (within m (3*s) (profile s)) *ᵥ beta+ε ω
    let bfit := fun ω ↦ GLSProjections.estimator (BalancedFixedSpace.design (within m (3*s) (profile s)))
      (BalancedCrossedLikelihood.covariance m (3*s) (fitt ω) (fitL ω)) *ᵥ y ω
    ∀ᵐ ω ∂P, ∀ (B : ℕ) (ξ : Fin B → Obs m (3*s) → ℝ),
      let rows := Fin.cons (y ω) (fun b ↦ CFC.sqrt (BalancedCrossedLikelihood.covariance m (3*s) (fitt ω) (fitL ω)) *ᵥ ξ b)
      rank (scaleScore (fun b j ↦ FiniteGridStatistics.gridStatistic useCvM
        (gridProcess m s (fitt ω) (fitL ω) (useIndicator j) (scale ω j)
          (bfit ω (Sum.inl ())) (bfit ω (Sum.inr ())) (rows b)))) 0=
      rank (fun b : Fin (B+1) ↦ -|((Fin.cons
        (((quadratic m s).transpose *ᵥ y ω) ()/
          (Real.sqrt (fitt ω)*Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ))))
        (fun b : Fin B ↦ ((quadratic m s).transpose *ᵥ ξ b) ()/Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ))) : Fin (B+1) → ℝ) b)|) 0 := by
  dsimp only
  filter_upwards [OmittedSlopeFittedSlope.nonzero_ae P m hm s hs l t ht u tau htau
    ε hε hmean hcov beta fitt fitL hft hfeasible] with ω hω
  intro B ξ
  rw [scalar_rank m hm s hs l (fitt ω) (hft ω) (fitL ω) (hfeasible ω)
    useCvM useIndicator (scale ω) (hscale ω) _ _ hω]
  congr 1
  funext b
  refine Fin.cases ?_ (fun i ↦ ?_) b
  · rfl
  · simp only [Fin.cons_succ]
    rw [reference_scalar m hm s hs l (fitt ω) (hft ω) (fitL ω) (hfeasible ω)]
end OmittedSlopeFAssembly
end ResidualProcesses

import ResidualProcesses.OmittedSlopeComponentConsistency
import ResidualProcesses.OmittedSlopeCoefficientConsistency
import ResidualProcesses.OmittedSlopeDiagnosticLaw
import ResidualProcesses.BalancedComponentCovariance

/-! Original omitted-slope fit assemblies: the actual global ML/REML
estimator conclusions and the exact original diagnostic law for measurable
likelihood-summary fits. Final power and calibration assertions are separate. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeFit
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry GaussianMatrixTransforms
open BalancedCrossedNoiseComparison StochasticBounds OrthogonalBlockBasis LikelihoodPrediction
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

variable [Nontrivial L]

/-- All estimator assertions from one original sampling model and actual
feasible global ML/REML fit; coefficient and component consistency are not
assumed. Zero components and arbitrary relative group growth are allowed. -/
theorem estimator_consistency
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (ε : (n : ℕ) → Ω → Obs (m n) (3*s n) → ℝ)
    (hmε : ∀ n, Measurable (ε n)) (hε : ∀ n, HasGaussianLaw (ε n) (P n))
    (hmean : ∀ n i, (∫ ω, ε n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (ε n) (P n)=trueCovariance (m n) (3*s n) (profile (s n)) l t u (tau n))
    (beta : ℕ → Unit ⊕ Unit → ℝ)
    (fitt : ℕ → Ω → ℝ) (fitL : ℕ → Ω → L → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω r, fitt n ω ≤ fitL n ω r)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a lam, 0 < a → (∀ r, a ≤ lam r) →
      let X := within (m n) (3*s n) (profile (s n))
      let y := BalancedFixedSpace.design X *ᵥ beta n+ε n ω
      objective restricted (m n) (3*s n) X (fitt n ω) (fitL n ω) y ≤
        objective restricted (m n) (3*s n) X a lam y) :
    Small P (fun n ω ↦ fitt n ω-(t+(2/3 : ℝ)*tau n)) ∧
      (∀ r, Converges P (fun n ω ↦ BalancedCrossedLikelihood.variances (m n) (3*s n)
        (fitt n ω) (fitL n ω) r) (u r)) ∧
      (∀ n ω, GLSProjections.estimator (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))))
        (BalancedCrossedLikelihood.covariance (m n) (3*s n) (fitt n ω) (fitL n ω))=
        GLSProjections.estimator (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n)))) 1) ∧
      ∀ f, Small P (fun n ω ↦
        (GLSProjections.estimator (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))))
          (BalancedCrossedLikelihood.covariance (m n) (3*s n) (fitt n ω) (fitL n ω)) *ᵥ
          (BalancedFixedSpace.design (within (m n) (3*s n) (profile (s n))) *ᵥ beta n+ε n ω)) f-beta n f) := by
  have hh := OmittedSlopeComponentConsistency.consistency P m hm s hs hmlim l t ht u hu tau htau K hK hupper
    ε hmε hε hmean hcov beta fitt fitL hft hfeasible restricted hfit
  refine ⟨hh.1,hh.2,?_,?_⟩
  · exact fun n ω ↦ OmittedSlopeGLS.repeated_estimator_eq_ols (m n) (hm n) (s n) (hs n) l
      (fitt n ω) (hft n ω) (fitL n ω) (hfeasible n ω)
  · exact OmittedSlopeCoefficientConsistency.consistency P m hm s hs hmlim l t u tau htau K hupper
      ε hε hmean hcov beta fitt fitL hft hfeasible


/-- The actual fitted relative covariance and square-root noise scale of
any feasible measurable likelihood-summary fit give precisely the stated
fresh-Gaussian conditional O law and the original R*xi reference marks. -/
theorem conditional_diagnostic (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (hE : 0 < dimension (E m rep x l)) (hH : 0 < dimension (H m rep x l))
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (ε : Ω → Obs m rep → ℝ) (hmε : Measurable ε) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m rep x l t u tau)
    (beta : Unit ⊕ Unit → ℝ)
    (fit : ((Obs m rep → ℝ) × ℝ) → ℝ × (L → ℝ)) (hmfit : Measurable fit)
    (hft : ∀ q, 0 < (fit q).1) (hfeasible : ∀ q r, (fit q).1 ≤ (fit q).2 r) :
    let Z := BalancedStackedIncidence.design m rep
    let D := BalancedFixedSpace.design (within m rep x)
    let y := fun ω ↦ D *ᵥ beta+ε ω
    let q := GaussianTwoBlockMarks.summary (E m rep x l) (H m rep x l)
    let a := fun y ↦ fit (LikelihoodSummaries.summary Z D y)
    let Γ := fun y ↦ BalancedComponentCovariance.relativeComponents m rep (a y).1 (a y).2
    (P.map (fun ω ↦ (q (y ω),(Real.sqrt (a (y ω)).1)⁻¹ •
      (DiagnosticDecomposition.diagnosticO Z D (Γ (y ω)) *ᵥ y ω)))).IsCondKernel
      (GaussianProjectedDirections.freshKernel (E m rep x l) (H m rep x l)
        (fun v ↦ Real.sqrt (fit (OmittedSlopeDiagnosticSummary.coarsen v)).1)
        (Real.continuous_sqrt.measurable.comp (hmfit.fst.comp OmittedSlopeDiagnosticSummary.coarsen_measurable))) ∧
    ∀ y, DiagnosticCovariance.secondaryO Z D (Γ y)=R m rep x := by
  dsimp only
  have hG q := BalancedComponentCovariance.relative_positive m hm rep hrep
    (fit q).1 (hft q) (fit q).2 (hfeasible q)
  constructor
  · exact OmittedSlopeDiagnosticLaw.conditional_kernel P m hm rep hrep x hx hx2 l hE hH
      t ht u tau htau ε hmε hε hmean hcov beta
      (fun q ↦ BalancedComponentCovariance.relativeComponents m rep (fit q).1 (fit q).2) hG
      (fun q ↦ Real.sqrt (fit q).1) (Real.continuous_sqrt.measurable.comp hmfit.fst)
  · intro y
    exact (BalancedStackedIncidence.diagnostic_matrices m hm rep hrep x hx hx2 l _ (hG _)).2
end OmittedSlopeFit
end ResidualProcesses

import ResidualProcesses.OmittedSlopeConditional
import ResidualProcesses.OmittedSlopeDiagnosticSummary
import ResidualProcesses.GaussianProjectedDirections

/-! Native original O diagnostic marks under an omitted slope have the exact
fresh-Gaussian conditional law stated in the manuscript. Fitted parameters
are measurable functions of the original likelihood summary. -/
open Matrix MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeDiagnosticLaw
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry
open GaussianMatrixTransforms OrthogonalBlockBasis OmittedSlopeDiagnosticSummary
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

/-- Complete native original-diagnostic conditional mark law for every
feasible likelihood-summary fit. Projectors, actual primary/reference marks,
summary sufficiency and the normalized fresh Gaussian kernel are derived. -/
theorem conditional_kernel (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (hE : 0 < dimension (E m rep x l)) (hH : 0 < dimension (H m rep x l))
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (ε : Ω → Obs m rep → ℝ) (hmε : Measurable ε) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m rep x l t u tau)
    (beta : Unit ⊕ Unit → ℝ)
    (G : ((Obs m rep → ℝ) × ℝ) → Matrix ((r : L) × Fin (m r)) ((r : L) × Fin (m r)) ℝ)
    (hG : ∀ q, (G q).PosSemidef)
    (scale : ((Obs m rep → ℝ) × ℝ) → ℝ) (hscale : Measurable scale) :
    let Z := BalancedStackedIncidence.design m rep
    let D := BalancedFixedSpace.design (within m rep x)
    let y := fun ω ↦ D *ᵥ beta+ε ω
    let q := GaussianTwoBlockMarks.summary (E m rep x l) (H m rep x l)
    let s := LikelihoodSummaries.summary Z D
    (P.map (fun ω ↦ (q (y ω),(scale (s (y ω)))⁻¹ •
      (DiagnosticDecomposition.diagnosticO Z D (G (s (y ω))) *ᵥ y ω)))).IsCondKernel
      (GaussianProjectedDirections.freshKernel (E m rep x l) (H m rep x l)
        (fun v ↦ scale (coarsen v)) (hscale.comp coarsen_measurable)) := by
  dsimp only
  letI : Nonempty (Fin (dimension (E m rep x l))) := ⟨⟨0,hE⟩⟩
  letI : Nonempty (Fin (dimension (H m rep x l))) := ⟨⟨0,hH⟩⟩
  have hh := OmittedSlopeConditional.conditional_kernel P m hm rep hrep x hx hx2 l hE hH
    t ht u tau htau ε hmε hε hmean hcov beta (fun v ↦ scale (coarsen v)) (hscale.comp coarsen_measurable)
  have hpE := E_projector m rep x l
  have hpH := H_projector m hm rep hrep x hx l
  rw [GaussianProjectedDirections.kernel_identity _ _ hpE.1 hpE.2 hpH.1 hpH.2
    (orthogonal m hm rep hrep x hx l)] at hh
  have he q : DiagnosticDecomposition.diagnosticO (BalancedStackedIncidence.design m rep)
      (BalancedFixedSpace.design (within m rep x)) (G q)=R m rep x :=
    (BalancedStackedIncidence.diagnostic_matrices m hm rep hrep x hx hx2 l _ (hG q)).1
  simp only [he,likelihood_summary m hm rep hrep x hx l]
  exact hh
end OmittedSlopeDiagnosticLaw
end ResidualProcesses

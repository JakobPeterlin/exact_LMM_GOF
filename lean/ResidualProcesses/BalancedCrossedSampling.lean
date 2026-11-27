import ResidualProcesses.BalancedCrossedLikelihood
import ResidualProcesses.GaussianEigenspaceSampling

/-! Actual balanced crossed likelihood energies from the original Gaussian
response model. The fixed mean is removed by the constructed projectors,
and each standardized factor/error block has the derived product normal law. -/

open MeasureTheory ProbabilityTheory Matrix
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedCrossedSampling

open BalancedCrossedCounts BalancedCrossedFixedSpectrum GaussianEigenspaceSampling
  OrthogonalBlockBasis GaussianMatrixTransforms RandomLMMKernels PredictionMatrices

variable {L F : Type*} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- Original intercept and within-group means vanish in every constructed
factor and error block. -/
theorem residual_mean_zero (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (j : L ⊕ Unit) : blocks m rep X (Sum.inr j)*BalancedFixedSpace.design X=0 := by
  have ho := (block_properties m hm rep hrep l₀ X hX).2.2.1
  exact PartitionedSpectralLikelihood.error_block_annihilates _ ho _
    (actual_fitted_projection m hm rep hrep l₀ X hX) j

/-- Sampling and energy identity in an actual original-response residual
block. This includes each centred factor and the remaining noise contrasts,
with zero variance components allowed through lambda_l >= t_0 > 0. -/
theorem residual_block_sampling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (t : ℝ) (lam : L → ℝ) (ht : 0 < t) (hlam : ∀ l, t ≤ lam l)
    (R : Ω → Obs m rep → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P)=0)
    (hcov : covarianceMatrix R P=BalancedCrossedLikelihood.covariance m rep t lam)
    (beta : Unit ⊕ F → ℝ) (j : L ⊕ Unit) :
    IdentDistrib
      (fun ω ↦ standardized (blocks m rep X (Sum.inr j)) (Sum.elim lam (fun _ ↦ t) j) *ᵥ R ω)
      id P (standardNormalLaw (Fin (dimension (blocks m rep X (Sum.inr j))))) ∧
    (∀ ω, sqNorm ((basis (blocks m rep X (Sum.inr j))).transpose *ᵥ
        (BalancedFixedSpace.design X *ᵥ beta+R ω))=
      Sum.elim lam (fun _ ↦ t) j*sqNorm
        (standardized (blocks m rep X (Sum.inr j)) (Sum.elim lam (fun _ ↦ t) j) *ᵥ R ω)) := by
  obtain ⟨hs,hi,_,_⟩ := block_properties m hm rep hrep l₀ X hX
  have hpos : 0 < Sum.elim lam (fun _ ↦ t) j :=
    BalancedCrossedLikelihood.blockValues_positive t lam ht hlam (Sum.inr j)
  have hc : covarianceMatrix R P*blocks m rep X (Sum.inr j)=
      Sum.elim lam (fun _ ↦ t) j • blocks m rep X (Sum.inr j) := by
    rw [hcov]
    exact BalancedCrossedLikelihood.covariance_actions m hm rep hrep l₀ X hX t lam (Sum.inr j)
  refine ⟨standardized_law P R hmR hR hmean _ (hs _) (hi _) _ hpos hc,?_⟩
  intro ω
  rw [mean_removed _ (hs _) (hi _) _ (residual_mean_zero m hm rep hrep l₀ X hX j) beta]
  exact coordinate_energy _ _ hpos (R ω)

end BalancedCrossedSampling
end ResidualProcesses

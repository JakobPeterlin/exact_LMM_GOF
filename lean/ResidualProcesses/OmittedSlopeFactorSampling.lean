import ResidualProcesses.OmittedSlopeGeometry
import ResidualProcesses.GaussianEigenspaceSampling

/-! Intercept-factor sampling under the actual omitted-slope covariance.
The omitted columns are orthogonal to every centred intercept factor; this
is derived on the original complete-cross observation index. -/
open Matrix MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeFactorSampling
open BalancedCrossedCounts BalancedIncidenceProjection RepeatedProfileDesign
open ProjectorFixedSplit OmittedSlopeGeometry GaussianEigenspaceSampling
open GaussianMatrixTransforms OrthogonalBlockBasis PredictionMatrices RandomLMMKernels
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

/-- Omitted slope covariance vanishes on every original intercept factor. -/
theorem factor_covariance (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l r : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) :
    trueCovariance m rep x l t u tau*centered (BalancedCrossedSpectrum.groups m rep) (groupSize m rep) r=
      (t+groupSize m rep r*u r) • centered (BalancedCrossedSpectrum.groups m rep) (groupSize m rep) r := by
  obtain ⟨hs,_,ho,_⟩ := BalancedCrossedSpectrum.block_properties m hm rep hrep
  have hz := (orthogonal_split _ (centered (BalancedCrossedSpectrum.groups m rep) (groupSize m rep) r)
    (hs (Sum.inr (Sum.inr ()))) _ (complement_contains_slope m hm rep hrep x hx l)
    (ho (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inr ())) (by simp))).1
  have hzr : fixedProjection (groupSlope m rep x l)*centered (BalancedCrossedSpectrum.groups m rep) (groupSize m rep) r=0 := by
    have hsym : (centered (BalancedCrossedSpectrum.groups m rep) (groupSize m rep) r).transpose=
        centered (BalancedCrossedSpectrum.groups m rep) (groupSize m rep) r := hs (Sum.inr (Sum.inl r))
    simpa only [Matrix.transpose_mul,hsym,fixed_symmetric,Matrix.transpose_zero] using congrArg Matrix.transpose hz
  rw [trueCovariance,Matrix.add_mul,Matrix.smul_mul,
    ScaledGramProjection.covariance _ _ (slopeScale_positive m hm rep x hx2 l) (slope_gram m hm rep x l),
    Matrix.smul_mul,hzr,smul_zero,smul_zero,add_zero]
  exact BalancedCrossedSpectrum.covariance_actions m hm rep hrep t u (Sum.inr (Sum.inl r))

/-- The actual likelihood factor energy has the same Gaussian sampling law
as the correctly specified intercept component, despite the omitted slope. -/
theorem factor_sampling (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l r : L)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (hu : ∀ r, 0 ≤ u r) (tau : ℝ)
    (ε : Ω → Obs m rep → ℝ) (hmε : Measurable ε) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m rep x l t u tau)
    (beta : Unit ⊕ Unit → ℝ) :
    let Q := BalancedCrossedFixedSpectrum.blocks m rep (within m rep x) (Sum.inr (Sum.inl r))
    let lam := t+groupSize m rep r*u r
    IdentDistrib (fun ω ↦ standardized Q lam *ᵥ ε ω) id P (standardNormalLaw (Fin (dimension Q))) ∧
    (∀ ω, BalancedCrossedLikelihood.factorEnergy m rep (within m rep x)
      (BalancedFixedSpace.design (within m rep x) *ᵥ beta+ε ω) r=
        lam*sqNorm (standardized Q lam *ᵥ ε ω)) := by
  dsimp only
  have hp := BalancedCrossedFixedSpectrum.block_properties m hm rep hrep l (within m rep x)
    (fun r ↦ intercept_within m rep x hx r)
  have hlam : 0 < t+groupSize m rep r*u r :=
    ht.trans_le (le_add_of_nonneg_right (mul_nonneg (group_size_positive m hm rep hrep r).le (hu r)))
  have hc := factor_covariance m hm rep hrep x hx hx2 l r t u tau
  refine ⟨standardized_law P ε hmε hε hmean _ (hp.1 _) (hp.2.1 _) _ hlam
    (by rw [hcov]; exact hc),?_⟩
  intro ω
  change sqNorm ((basis _).transpose *ᵥ (BalancedFixedSpace.design (within m rep x) *ᵥ beta+ε ω))=_
  rw [mean_removed _ (hp.1 _) (hp.2.1 _) _
    (BalancedCrossedSampling.residual_mean_zero m hm rep hrep l _
      (fun r ↦ intercept_within m rep x hx r) (Sum.inl r)) beta]
  exact coordinate_energy _ _ hlam (ε ω)

end OmittedSlopeFactorSampling
end ResidualProcesses

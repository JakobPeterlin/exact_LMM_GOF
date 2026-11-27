import ResidualProcesses.OmittedSlopeGeometry
import ResidualProcesses.OmittedSlopeSampling
import ResidualProcesses.GaussianTwoBlockMarks
import ResidualProcesses.BalancedCrossedNoiseComparison

/-! The native omitted-slope conditioning variables retain the actual
ML/REML likelihood. Fitting based on this summary therefore uses no residual
direction, despite misspecification of the working covariance. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeLikelihoodSummary
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry
open GaussianTwoBlockMarks OrthogonalBlockBasis PredictionMatrices
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Native intercept-factor projectors annihilate the working residual. -/
theorem factor_annihilates_residual
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l r : L) :
    BalancedCrossedFixedSpectrum.blocks m rep (within m rep x) (Sum.inr (Sum.inl r))*R m rep x=0 := by
  have hh := (BalancedCrossedFixedSpectrum.block_properties m hm rep hrep l (within m rep x)
    (fun r ↦ intercept_within m rep x hx r)).2.2.1
  exact hh (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inr ())) (by simp)

/-- The exact observed factor energy is a function of the actual
complementary response, regardless of the omitted residual directions. -/
theorem factor_energy_summary
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) (y : Obs m rep → ℝ) (r : L) :
    BalancedCrossedLikelihood.factorEnergy m rep (within m rep x) y r=
      BalancedCrossedLikelihood.factorEnergy m rep (within m rep x)
        (summary (E m rep x l) (H m rep x l) y).1 r := by
  let Q := BalancedCrossedFixedSpectrum.blocks m rep (within m rep x) (Sum.inr (Sum.inl r))
  obtain ⟨hs,hi,_,_⟩ := BalancedCrossedFixedSpectrum.block_properties m hm rep hrep l (within m rep x)
    (fun r ↦ intercept_within m rep x hx r)
  have hQ : Q*(1-E m rep x l-H m rep x l)=Q := by
    have hr := factor_annihilates_residual m hm rep hrep x hx l r
    have he : (1-E m rep x l-H m rep x l)=(1-R m rep x) := by rw [decomposition m rep x l]; abel
    rw [he,Matrix.mul_sub,Matrix.mul_one,hr,sub_zero]
  have hQs : Q.transpose=Q := hs (Sum.inr (Sum.inl r))
  have hbt : (basis Q).transpose*Q=(basis Q).transpose := by
    simpa only [Matrix.transpose_mul,hQs] using congrArg Matrix.transpose (projector_basis Q (hs _) (hi _))
  have hb : (basis Q).transpose*(1-E m rep x l-H m rep x l)=(basis Q).transpose := by
    calc
      _ = ((basis Q).transpose*Q)*(1-E m rep x l-H m rep x l) := by rw [hbt]
      _ = _ := by rw [Matrix.mul_assoc,hQ,hbt]
  change sqNorm ((basis Q).transpose *ᵥ y)=sqNorm ((basis Q).transpose *ᵥ ((1-E m rep x l-H m rep x l) *ᵥ y))
  rw [Matrix.mulVec_mulVec,hb]

/-- The complete working residual energy is the sum of the two observed
energies retained for the conditional direction law. -/
theorem error_energy_summary
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) (y : Obs m rep → ℝ) :
    BalancedCrossedLikelihood.errorEnergy m rep (within m rep x) y=
      (summary (E m rep x l) (H m rep x l) y).2.1+
        (summary (E m rep x l) (H m rep x l) y).2.2 := by
  obtain ⟨hs,hi,_,_⟩ := BalancedCrossedFixedSpectrum.block_properties m hm rep hrep l (within m rep x)
    (fun r ↦ intercept_within m rep x hx r)
  change sqNorm ((basis (R m rep x)).transpose *ᵥ y)=_
  have hRs : (R m rep x).transpose=R m rep x := hs (Sum.inr (Sum.inr ()))
  have hRi : R m rep x*R m rep x=R m rep x := hi (Sum.inr (Sum.inr ()))
  rw [← OmittedSlopeSampling.projection_energy _ hRs hRi]
  exact OmittedSlopeSampling.residual_energy m hm rep hrep x hx l y

noncomputable def summaryObjective (restricted : Bool) (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ)
    (t : ℝ) (lam : L → ℝ) (q : (Obs m rep → ℝ) × ℝ × ℝ) : ℝ :=
  (if restricted then 0 else Real.log (SpectralBoundaryLikelihood.constantEigenvalue t lam)+Real.log t)+
  (BalancedCrossedLikelihood.errorDegrees m rep (within m rep x) : ℝ)*Real.log t+
  (q.2.1+q.2.2)/t+∑ r, BoundaryLikelihood.loss ((m r-1 : ℕ) : ℝ)
    (BalancedCrossedLikelihood.factorEnergy m rep (within m rep x) q.1 r) (lam r)

/-- Actual matrix ML and complete-contrast REML objectives factor exactly
through the observable two-energy summary, at every feasible covariance. -/
theorem objective_summary (restricted : Bool)
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) (y : Obs m rep → ℝ) :
    BalancedCrossedNoiseComparison.objective restricted m rep (within m rep x) t lam y=
      summaryObjective restricted m rep x t lam (summary (E m rep x l) (H m rep x l) y) := by
  have hX r := intercept_within m rep x hx r
  cases restricted
  · rw [BalancedCrossedNoiseComparison.objective,
      BalancedCrossedLikelihood.ml_objective m hm rep hrep l _ hX
        (design_injective m hm rep hrep x hx hx2 l) t lam ht hlam,
      error_energy_summary m hm rep hrep x hx l]
    simp only [factor_energy_summary m hm rep hrep x hx l y,summaryObjective,Bool.false_eq_true,ite_false,
      Fintype.card_unit,Nat.cast_add,Nat.cast_one]
    ring
  · rw [BalancedCrossedNoiseComparison.objective,
      BalancedCrossedLikelihood.reml_objective m hm rep hrep l _ hX t lam ht hlam,
      error_energy_summary m hm rep hrep x hx l]
    simp only [factor_energy_summary m hm rep hrep x hx l y,summaryObjective,ite_true,zero_add]
end OmittedSlopeLikelihoodSummary
end ResidualProcesses

import ResidualProcesses.BalancedStackedIncidence
import ResidualProcesses.OmittedSlopeLikelihoodSummary
import ResidualProcesses.LikelihoodSummaries

/-! The native two-energy conditioning summary retains the original
likelihood summary and all fitted partial/full O orderings. -/
open Matrix Finset MeasureTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeDiagnosticSummary
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def coarsen {I : Type*} (q : (I → ℝ) × ℝ × ℝ) : (I → ℝ) × ℝ :=
  (q.1,q.2.1+q.2.2)

theorem coarsen_measurable {I : Type*} [Fintype I] : Measurable (coarsen (I := I)) := by
  unfold coarsen
  fun_prop

/-- The native conditional complementary response is exactly (I-R)y. -/
theorem complementary_summary (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) (y : Obs m rep → ℝ) :
    (GaussianTwoBlockMarks.summary (E m rep x l) (H m rep x l) y).1=(1-R m rep x) *ᵥ y := by
  unfold GaussianTwoBlockMarks.summary
  have he : 1-E m rep x l-H m rep x l=1-R m rep x := by rw [decomposition m rep x l]; abel
  rw [he]

/-- Coarsening the two observed energies recovers the exact native original
likelihood summary. Thus any measurable likelihood-summary fit is also a
measurable rule on the conditional variables used by the two-direction law. -/
theorem likelihood_summary (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) (y : Obs m rep → ℝ) :
    LikelihoodSummaries.summary (BalancedStackedIncidence.design m rep) (BalancedFixedSpace.design (within m rep x)) y=
      coarsen (GaussianTwoBlockMarks.summary (E m rep x l) (H m rep x l) y) := by
  simp only [LikelihoodSummaries.summary,ProjectedLikelihood.meanProjection,
    BalancedStackedIncidence.noise_projection m hm rep hrep x hx l,coarsen]
  apply Prod.ext
  · exact (complementary_summary m rep x l y).symm
  · exact OmittedSlopeSampling.residual_energy m hm rep hrep x hx l y

/-- Actual full and selected-factor O orderings use only the retained
complementary response once the summary-measurable fitted parameters are fixed. -/
theorem ordering_summary (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L)
    (G J : ((Obs m rep → ℝ) × ℝ) → Matrix ((r : L) × Fin (m r)) ((r : L) × Fin (m r)) ℝ)
    (t : ((Obs m rep → ℝ) × ℝ) → ℝ)
    (hG : ∀ q, (G q).PosSemidef) (ht : ∀ q, 0 < t q) (y : Obs m rep → ℝ) :
    let q := coarsen (GaussianTwoBlockMarks.summary (E m rep x l) (H m rep x l) y)
    LikelihoodSummaries.partialOrderingMatrix (BalancedStackedIncidence.design m rep)
      (BalancedFixedSpace.design (within m rep x)) (G q) (J q) (t q) *ᵥ y=
    LikelihoodSummaries.partialOrderingMatrix (BalancedStackedIncidence.design m rep)
      (BalancedFixedSpace.design (within m rep x)) (G q) (J q) (t q) *ᵥ
      (GaussianTwoBlockMarks.summary (E m rep x l) (H m rep x l) y).1 := by
  have hh := LikelihoodSummaries.actual_fitted_ordering_summary (BalancedStackedIncidence.design m rep)
    (BalancedFixedSpace.design (within m rep x)) G J t hG ht y
  rw [likelihood_summary m hm rep hrep x hx l y] at hh
  exact hh

/-- The resulting actual ordering rule is measurable in the native
conditional summaries whenever the fit-selection rule is measurable. -/
theorem ordering_measurable (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ)
    (G J : ((Obs m rep → ℝ) × ℝ) → Matrix ((r : L) × Fin (m r)) ((r : L) × Fin (m r)) ℝ)
    (t : ((Obs m rep → ℝ) × ℝ) → ℝ) (hG : Measurable G) (hJ : Measurable J) (ht : Measurable t) :
    Measurable (fun q : (Obs m rep → ℝ) × ℝ × ℝ ↦
      LikelihoodSummaries.partialOrderingMatrix (BalancedStackedIncidence.design m rep)
        (BalancedFixedSpace.design (within m rep x)) (G (coarsen q)) (J (coarsen q)) (t (coarsen q)) *ᵥ q.1) := by
  exact (LikelihoodSummaries.fitted_ordering_summary_measurable (BalancedStackedIncidence.design m rep)
    (BalancedFixedSpace.design (within m rep x)) G J t hG hJ ht).comp coarsen_measurable
end OmittedSlopeDiagnosticSummary
end ResidualProcesses

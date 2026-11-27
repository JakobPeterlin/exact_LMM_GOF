import ResidualProcesses.OmittedSlopeCoefficientMoments

/-! The actual feasible GLS slope has a continuous, nondegenerate Gaussian
law in the repeated omitted-slope model, even if its true coefficient is zero. -/
open Matrix MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeFittedSlope
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry RepeatedProfileOLS
open GaussianMatrixTransforms OmittedSlopeCoefficientMoments
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

/-- Exact native coefficient-error law, with the actual covariance reduced
to observation and omitted-slope contributions. -/
theorem error_law (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ)
    (ε : Ω → Obs m (3*s) → ℝ) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m (3*s) (profile s) l t u tau) :
    HasLaw (fun ω ↦ (averages m (3*s) (profile s) *ᵥ ε ω) (Sum.inr ()))
      (gaussianReal 0 (t/profileEnergy m (3*s) (profile s)+tau/(m l : ℝ)).toNNReal) P := by
  let A := averages m (3*s) (profile s)
  have hg := (matrix_gaussian ε hε A).eval (Sum.inr ())
  have hmA := matrix_centered ε (fun i ↦ (hε.eval i).integrable) hmean A (Sum.inr ())
  have hc := matrix_cross_covariance ε (fun i ↦ (hε.eval i).memLp_two) A A (Sum.inr ()) (Sum.inr ())
  rw [hcov,averaging_covariance m hm (3*s) (by omega) _ (sum_profile s) (repeated_energy_positive s hs) l,
    reduced_variances m hm (3*s) (by omega) _ (repeated_energy_positive s hs) l] at hc
  have hv : Var[fun ω ↦ (A *ᵥ ε ω) (Sum.inr ());P]=t/profileEnergy m (3*s) (profile s)+tau/(m l : ℝ) := by
    simpa only [covariance_self hg.aemeasurable,Matrix.diagonal_apply_eq,Sum.elim_inr] using hc
  refine ⟨hg.aemeasurable,?_⟩
  rw [hg.map_eq_gaussianReal,hmA,hv]

/-- Every feasible fitted GLS slope, even under data-dependent covariance
selection, has the same exact marginal law as OLS. -/
theorem fitted_law (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ)
    (ε : Ω → Obs m (3*s) → ℝ) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m (3*s) (profile s) l t u tau)
    (beta : Unit ⊕ Unit → ℝ) (fitt : Ω → ℝ) (fitL : Ω → L → ℝ)
    (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω r, fitt ω ≤ fitL ω r) :
    HasLaw (fun ω ↦ (GLSProjections.estimator (BalancedFixedSpace.design (within m (3*s) (profile s)))
      (BalancedCrossedLikelihood.covariance m (3*s) (fitt ω) (fitL ω)) *ᵥ
        (BalancedFixedSpace.design (within m (3*s) (profile s)) *ᵥ beta+ε ω)) (Sum.inr ()))
      (gaussianReal (beta (Sum.inr ())) (t/profileEnergy m (3*s) (profile s)+tau/(m l : ℝ)).toNNReal) P := by
  have hh := gaussianReal_const_add (error_law P m hm s hs l t u tau ε hε hmean hcov) (beta (Sum.inr ()))
  simp only [zero_add] at hh
  have he : (fun ω ↦ beta (Sum.inr ())+(averages m (3*s) (profile s) *ᵥ ε ω) (Sum.inr ()))=
      (fun ω ↦ (GLSProjections.estimator (BalancedFixedSpace.design (within m (3*s) (profile s)))
        (BalancedCrossedLikelihood.covariance m (3*s) (fitt ω) (fitL ω)) *ᵥ
          (BalancedFixedSpace.design (within m (3*s) (profile s)) *ᵥ beta+ε ω)) (Sum.inr ())) := by
    funext ω
    have hx := congrFun (fitted_error m hm (3*s) (by omega) _ (sum_profile s)
      (repeated_energy_positive s hs) l (fitt ω) (hft ω) (fitL ω) (hfeasible ω) beta (ε ω)) (Sum.inr ())
    simp only [Pi.sub_apply] at hx
    linarith
  rw [he] at hh
  exact hh

/-- A zero true slope creates no exceptional finite-sample failure: the
actual fitted slope is nonzero almost surely whenever t>0. -/
theorem nonzero_ae (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (ε : Ω → Obs m (3*s) → ℝ) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m (3*s) (profile s) l t u tau)
    (beta : Unit ⊕ Unit → ℝ) (fitt : Ω → ℝ) (fitL : Ω → L → ℝ)
    (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω r, fitt ω ≤ fitL ω r) :
    ∀ᵐ ω ∂P, (GLSProjections.estimator (BalancedFixedSpace.design (within m (3*s) (profile s)))
      (BalancedCrossedLikelihood.covariance m (3*s) (fitt ω) (fitL ω)) *ᵥ
        (BalancedFixedSpace.design (within m (3*s) (profile s)) *ᵥ beta+ε ω)) (Sum.inr ())≠0 := by
  haveI : Nonempty (BalancedDesign.Cells m) := ⟨fun r ↦ ⟨0,hm r⟩⟩
  have hB : 0 < profileEnergy m (3*s) (profile s) :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (repeated_energy_positive s hs)
  have hv : 0 < t/profileEnergy m (3*s) (profile s)+tau/(m l : ℝ) :=
    add_pos_of_pos_of_nonneg (div_pos ht hB) (div_nonneg htau (Nat.cast_nonneg _))
  haveI := nullSingletonClass_gaussianReal (μ := beta (Sum.inr ())) (Real.toNNReal_pos.mpr hv).ne'
  have hl := fitted_law P m hm s hs l t u tau ε hε hmean hcov beta fitt fitL hft hfeasible
  have hz := hl.measure_eq (p := fun x : ℝ ↦ x=0) (measurableSet_singleton 0)
  rw [ae_iff]
  simpa only [not_not,Set.ofPred_eq_eq_singleton,measure_singleton] using hz
end OmittedSlopeFittedSlope
end ResidualProcesses

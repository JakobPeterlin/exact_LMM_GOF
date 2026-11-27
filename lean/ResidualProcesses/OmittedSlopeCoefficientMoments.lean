import ResidualProcesses.RepeatedProfileOLS
import ResidualProcesses.OmittedSlopeGLS
import ResidualProcesses.ProjectedMoments

/-! Exact fixed-coefficient sampling covariances from the original omitted-
slope covariance. No distributional premise on an estimated coefficient is
used. This also identifies feasible working GLS with the native averages. -/
open Matrix Finset MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeCoefficientMoments
open BalancedCrossedCounts BalancedCrossedSpectrum RepeatedProfileDesign RepeatedProfileOLS
open OmittedSlopeGeometry BalancedIncidenceProjection ProjectorFixedSplit
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def normalizers (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ 1/(Fintype.card (Obs m rep) : ℝ)) (fun _ ↦ 1/profileEnergy m rep x)
noncomputable def fixedEigenvalues (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ t+∑ r, groupSize m rep r*u r) (fun _ ↦ t+tau*slopeScale m rep x l)

/-- Native averaging coefficients are normalized fixed-design columns. -/
theorem averages_transpose (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) :
    (averages m rep x).transpose=BalancedFixedSpace.design (within m rep x)*Matrix.diagonal (normalizers m rep x) := by
  ext i f
  rcases f with ⟨⟩ | ⟨⟩ <;>
    simp [Matrix.mul_diagonal,Matrix.transpose_apply,averages,normalizers,
      BalancedFixedSpace.design,BalancedFixedSpace.intercept,within,Matrix.fromCols,div_eq_mul_inv]

/-- Original true covariance preserves both fixed columns, with explicit
and different eigenvalues. Omitted slopes do not affect the intercept. -/
theorem fixed_actions (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) :
    trueCovariance m rep x l t u tau*BalancedFixedSpace.design (within m rep x)=
      BalancedFixedSpace.design (within m rep x)*Matrix.diagonal (fixedEigenvalues m rep x l t u tau) := by
  letI : Nonempty (Obs m rep) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,hrep⟩)⟩
  let J : Matrix (Obs m rep) Unit ℝ := BalancedFixedSpace.intercept
  have hJ : (constant : Matrix (Obs m rep) (Obs m rep) ℝ)*J=J := by
    have hh := GeneralProjection.residual_matrix_annihilates J
    rw [BalancedFixedSpace.intercept_residual Fintype.card_pos,Matrix.sub_mul,Matrix.one_mul] at hh
    exact (sub_eq_zero.mp hh).symm
  have hz := (BalancedCrossedFixedSpectrum.within_space m hm rep hrep l (groupSlope m rep x l)
    (fun r ↦ intercept_slope m rep x hx l r)).1
  have hzt : (groupSlope m rep x l).transpose*(constant : Matrix (Obs m rep) (Obs m rep) ℝ)=0 := by
    simpa only [Matrix.transpose_mul,constant_symmetric,Matrix.transpose_zero] using congrArg Matrix.transpose hz
  have hbase : covariance (groups m rep) t u*(constant : Matrix (Obs m rep) (Obs m rep) ℝ)=
      (t+∑ r, groupSize m rep r*u r) • constant :=
    BalancedCrossedSpectrum.covariance_actions m hm rep hrep t u (Sum.inl ())
  have hc : trueCovariance m rep x l t u tau*(constant : Matrix (Obs m rep) (Obs m rep) ℝ)=
      (t+∑ r, groupSize m rep r*u r) • constant := by
    rw [trueCovariance,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,hzt,Matrix.mul_zero,smul_zero,add_zero,hbase]
  have hCJ : trueCovariance m rep x l t u tau*J=(t+∑ r, groupSize m rep r*u r) • J := by
    calc
      _ = trueCovariance m rep x l t u tau*((constant : Matrix (Obs m rep) (Obs m rep) ℝ)*J) := by rw [hJ]
      _ = _ := by rw [← Matrix.mul_assoc,hc,Matrix.smul_mul,hJ]
  have hw := covariance_within (groups m rep) (within m rep x) (fun r ↦ intercept_within m rep x hx r) t u
  have hg := ScaledGramProjection.covariance _ _ (slopeScale_positive m hm rep x hx2 l) (slope_gram m hm rep x l)
  have hCX : trueCovariance m rep x l t u tau*within m rep x=(t+tau*slopeScale m rep x l) • within m rep x := by
    rw [trueCovariance,Matrix.add_mul,hw,Matrix.smul_mul,hg,Matrix.smul_mul,slope_contains_within,smul_smul,add_smul]
  rw [BalancedFixedSpace.design,Matrix.mul_fromCols]
  ext i f
  rcases f with ⟨⟩ | ⟨⟩
  · simpa only [J,Matrix.fromCols_apply_inl,Matrix.mul_diagonal,fixedEigenvalues,Sum.elim_inl,
      BalancedFixedSpace.intercept,Matrix.smul_apply,smul_eq_mul,mul_one,one_mul] using congrArg (fun M ↦ M i ()) hCJ
  · simpa only [Matrix.fromCols_apply_inr,Matrix.mul_diagonal,fixedEigenvalues,Sum.elim_inr,
      Matrix.smul_apply,smul_eq_mul,mul_comm] using congrArg (fun M ↦ M i ()) hCX

/-- Exact covariance of the two native coefficient errors. -/
theorem averaging_covariance (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) :
    averages m rep x*trueCovariance m rep x l t u tau*(averages m rep x).transpose=
      Matrix.diagonal (fun f ↦ fixedEigenvalues m rep x l t u tau f*normalizers m rep x f) := by
  rw [averages_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (trueCovariance m rep x l t u tau),
    fixed_actions m hm rep hrep x hx hx2 l,← Matrix.mul_assoc,← Matrix.mul_assoc,averages_left_inverse m hm rep hrep x hx hx2,
    Matrix.one_mul,Matrix.diagonal_mul_diagonal]

/-- The apparent covariance eigenvalues reduce to the familiar original
intercept and slope variance formulas, including zero components. -/
theorem coefficient_variances (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) :
    (fun f ↦ fixedEigenvalues m rep x l t u tau f*normalizers m rep x f)=
      Sum.elim (fun _ : Unit ↦ t/(Fintype.card (Obs m rep) : ℝ)+
        ∑ r, groupSize m rep r*u r/(Fintype.card (Obs m rep) : ℝ))
        (fun _ : Unit ↦ t/profileEnergy m rep x+tau*slopeScale m rep x l/profileEnergy m rep x) := by
  funext f
  rcases f with ⟨⟩ | ⟨⟩
  · simp only [fixedEigenvalues,normalizers,Sum.elim_inl,mul_one_div,add_div,Finset.sum_div]
  · simp only [fixedEigenvalues,normalizers,Sum.elim_inr,mul_one_div,add_div]

/-- Reduced variance expressions in the native sample and group counts. -/
theorem reduced_variances (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) :
    (fun f ↦ fixedEigenvalues m rep x l t u tau f*normalizers m rep x f)=
      Sum.elim (fun _ : Unit ↦ t/(Fintype.card (Obs m rep) : ℝ)+∑ r, u r/(m r : ℝ))
        (fun _ : Unit ↦ t/profileEnergy m rep x+tau/(m l : ℝ)) := by
  letI : Nonempty (Obs m rep) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,hrep⟩)⟩
  letI : Nonempty (BalancedDesign.Cells m) := ⟨fun r ↦ ⟨0,hm r⟩⟩
  have hN : (Fintype.card (Obs m rep) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : profileEnergy m rep x≠0 := (mul_pos (by exact_mod_cast Fintype.card_pos) hx2).ne'
  rw [coefficient_variances]
  funext f
  rcases f with f | f
  · simp only [Sum.elim_inl]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [groupSize]
    field_simp
  · simp only [Sum.elim_inr]
    congr 1
    have he : slopeScale m rep x l=profileEnergy m rep x/(m l : ℝ) := by
      simp only [slopeScale,profileEnergy]
      ring
    rw [he]
    field_simp

/-- From original centered Gaussian sampling, the exact second moments of
both coefficient errors equal the explicit sampling variances. -/
theorem sampling_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ)
    (ε : Ω → Obs m rep → ℝ) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : GaussianMatrixTransforms.covarianceMatrix ε P=trueCovariance m rep x l t u tau) :
    ∀ f, Integrable (fun ω ↦ ((averages m rep x *ᵥ ε ω) f)^2) P ∧
      (∫ ω, ((averages m rep x *ᵥ ε ω) f)^2 ∂P)=
        Sum.elim (fun _ : Unit ↦ t/(Fintype.card (Obs m rep) : ℝ)+∑ r, u r/(m r : ℝ))
          (fun _ : Unit ↦ t/profileEnergy m rep x+tau/(m l : ℝ)) f := by
  intro f
  have hg := GaussianMatrixTransforms.matrix_gaussian ε hε (averages m rep x)
  refine ⟨(hg.eval f).memLp_two.integrable_sq,?_⟩
  have hmA := GaussianMatrixTransforms.matrix_centered ε (fun i ↦ (hε.eval i).integrable) hmean (averages m rep x) f
  have hh := GaussianMatrixTransforms.matrix_cross_covariance ε (fun i ↦ (hε.eval i).memLp_two)
    (averages m rep x) (averages m rep x) f f
  rw [hcov,averaging_covariance m hm rep hrep x hx hx2 l,reduced_variances m hm rep hrep x hx2 l] at hh
  simpa only [ProbabilityTheory.covariance,hmA,sub_zero,← pow_two,Matrix.diagonal_apply_eq] using hh

/-- At every feasible data-dependent covariance, the actual GLS error is
exactly the native averaging transform of the original sampling noise. -/
theorem fitted_error (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (a : ℝ) (ha : 0 < a) (lam : L → ℝ) (hlam : ∀ r, a ≤ lam r)
    (beta : Unit ⊕ Unit → ℝ) (ε : Obs m rep → ℝ) :
    GLSProjections.estimator (BalancedFixedSpace.design (within m rep x))
      (BalancedCrossedLikelihood.covariance m rep a lam) *ᵥ
      (BalancedFixedSpace.design (within m rep x) *ᵥ beta+ε)-beta=averages m rep x *ᵥ ε := by
  rw [OmittedSlopeGLS.estimator_eq_ols m hm rep hrep x hx hx2 l a ha lam hlam,
    estimator m hm rep hrep x hx hx2 l,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    averages_left_inverse m hm rep hrep x hx hx2,Matrix.one_mulVec,add_sub_cancel_left]
end OmittedSlopeCoefficientMoments
end ResidualProcesses

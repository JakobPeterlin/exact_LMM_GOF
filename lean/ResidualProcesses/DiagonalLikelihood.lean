import ResidualProcesses.REMLProjected

/-! Actual profiled ML and orthonormal-contrast REML objectives in eigenvector
coordinates. Fixed effects are fitted coordinates; all covariance-dependent
log determinant terms, including those on fitted coordinates, are retained. -/

open Matrix Finset

set_option autoImplicit false

namespace ResidualProcesses
namespace DiagonalLikelihood

open GLSProjections ProjectedLikelihood REMLProjected

variable {F R : Type*} [Fintype F] [Fintype R] [DecidableEq F] [DecidableEq R]

noncomputable def fixedDesign : Matrix (F ⊕ R) F ℝ := Matrix.fromRows 1 0
noncomputable def contrasts : Matrix (F ⊕ R) R ℝ := Matrix.fromRows 0 1
noncomputable def covariance (a : F → ℝ) (b : R → ℝ) : Matrix (F ⊕ R) (F ⊕ R) ℝ :=
  Matrix.diagonal (Sum.elim a b)

/-- Pointwise reciprocal diagonal entries give the genuine matrix inverse. -/
theorem diagonal_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (ha : ∀ i, a i ≠ 0) :
    (Matrix.diagonal a)⁻¹=Matrix.diagonal (fun i ↦ (a i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (ha _)]
  exact Matrix.diagonal_one

/-- Exact diagonal log determinant. -/
theorem diagonal_logdet {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (ha : ∀ i, a i ≠ 0) :
    Real.log (Matrix.diagonal a).det=∑ i, Real.log (a i) := by
  rw [Matrix.det_diagonal,Real.log_prod (fun i _ ↦ ha i)]

/-- GLS fits each designated fixed-effect coordinate exactly, independently
of every candidate positive covariance eigenvalue. -/
theorem estimator_identity (a : F → ℝ) (b : R → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    estimator fixedDesign (covariance a b)=Matrix.fromCols 1 0 := by
  have hne : ∀ j, Sum.elim a b j ≠ 0 := by intro j; cases j with
    | inl j => exact (ha j).ne'
    | inr j => exact (hb j).ne'
  have hinfo : information fixedDesign (covariance a b)=Matrix.diagonal (fun i ↦ (a i)⁻¹) := by
    rw [information,covariance,diagonal_inverse _ hne]
    ext i j
    by_cases h : i=j <;> simp [fixedDesign,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.diagonal_apply,Matrix.one_apply,h,eq_comm]
  rw [estimator,hinfo,diagonal_inverse _ (fun i ↦ inv_ne_zero (ha i).ne'),covariance,diagonal_inverse _ hne]
  ext i j
  cases j with
  | inl j =>
    by_cases h : i=j <;> simp [fixedDesign,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.one_apply,h,eq_comm,(ha j).ne']
  | inr j => simp [fixedDesign,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.one_apply]

/-- Actual ML profiling retains log determinants on fixed coordinates. -/
theorem profiled_objective (a : F → ℝ) (b : R → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (y : F ⊕ R → ℝ) :
    profiledObjective fixedDesign (covariance a b) y=
      (∑ i, Real.log (a i))+(∑ i, (Real.log (b i)+(y (Sum.inr i))^2/b i)) := by
  have hne : ∀ j, Sum.elim a b j ≠ 0 := by intro j; cases j with
    | inl j => exact (ha j).ne'
    | inr j => exact (hb j).ne'
  rw [profiledObjective,estimator_identity a b ha hb,covariance,diagonal_logdet _ hne,diagonal_inverse _ hne]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simp [fixedDesign,Matrix.fromRows_mulVec,Matrix.fromCols_mulVec,Matrix.mulVec_diagonal,
    dotProduct,Fintype.sum_sum_type,Finset.sum_add_distrib,pow_two,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,add_assoc]

/-- The contrast columns form an orthonormal basis of the original fixed
residual space, rather than an arbitrary lower-dimensional contrast choice. -/
theorem contrast_basis :
    (contrasts (F := F) (R := R)).transpose*(contrasts (F := F) (R := R))=1 ∧
    (contrasts (F := F) (R := R))*(contrasts (F := F) (R := R)).transpose=GeneralProjection.residualMatrix (fixedDesign (F := F) (R := R)) := by
  constructor
  · simp [contrasts,Matrix.transpose_fromRows,Matrix.fromCols_mul_fromRows]
  · apply ProjectionGeometry.residual_unique
    · simp [Matrix.transpose_mul,Matrix.transpose_transpose]
    · simp [contrasts,fixedDesign,Matrix.transpose_fromRows,Matrix.fromCols_mul_fromRows,
        Matrix.mul_assoc,mul_comm,mul_left_comm]
    · intro y
      refine ⟨fun i ↦ y (Sum.inl i),?_⟩
      ext j
      cases j <;> simp [contrasts,fixedDesign,Matrix.mulVec_mulVec,Matrix.fromRows_mulVec,
        Matrix.transpose_fromRows,Matrix.fromCols_mulVec]

/-- Exact restricted likelihood in the complete orthonormal error contrasts. -/
theorem restricted_objective (a : F → ℝ) (b : R → ℝ)
    (hb : ∀ i, 0 < b i) (y : F ⊕ R → ℝ) :
    contrastObjective contrasts (covariance a b) y=
      ∑ i, (Real.log (b i)+(y (Sum.inr i))^2/b i) := by
  have hC : contrastCovariance contrasts (covariance a b)=Matrix.diagonal b := by
    ext i j
    by_cases h : i=j <;> simp [contrastCovariance,contrasts,covariance,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.diagonal_apply,Matrix.one_apply,h,eq_comm]
  rw [contrastObjective,hC,diagonal_logdet _ (fun i ↦ (hb i).ne'),diagonal_inverse _ (fun i ↦ (hb i).ne')]
  simp [contrasts,Matrix.transpose_fromRows,Matrix.fromCols_mulVec,Matrix.mulVec_diagonal,
    dotProduct,Finset.sum_add_distrib,pow_two,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,add_assoc]

end DiagonalLikelihood
end ResidualProcesses

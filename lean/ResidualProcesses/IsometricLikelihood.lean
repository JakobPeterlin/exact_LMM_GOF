import ResidualProcesses.OrthogonalLikelihood

/-! Likelihood transport by a complete orthonormal coordinate matrix with
possibly different row and column index types. Both inverse identities are
proved by the eigenspace construction, so no indexing convention is assumed. -/

open Matrix
set_option autoImplicit false

namespace ResidualProcesses
namespace IsometricLikelihood

open GLSProjections ProjectedLikelihood REMLProjected

variable {I J F R : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype R]
  [DecidableEq I] [DecidableEq J] [DecidableEq F] [DecidableEq R]

theorem coordinate_count (U : Matrix I J ℝ) (hU : U.transpose*U=1) (hUt : U*U.transpose=1) :
    Fintype.card J=Fintype.card I := by
  have hh := Matrix.trace_mul_comm U.transpose U
  rw [hU,hUt,Matrix.trace_one,Matrix.trace_one] at hh
  exact_mod_cast hh

theorem covariance_determinant (U : Matrix I J ℝ) (C : Matrix J J ℝ)
    (hU : U.transpose*U=1) (hUt : U*U.transpose=1) :
    (U*C*U.transpose).det=C.det := by
  let e : J ≃ I := Fintype.equivOfCardEq (coordinate_count U hU hUt)
  have h : (U.submatrix e id).transpose*U.submatrix e id=1 := by
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv]
    simpa only [hU,Matrix.submatrix_id_id]
  have he : (U*C*U.transpose).submatrix e e=
      U.submatrix e id*C*(U.submatrix e id).transpose := by
    rw [Matrix.transpose_submatrix]
    change (U*C*U.transpose).submatrix e e=U.submatrix e (Equiv.refl J)*C.submatrix (Equiv.refl J) (Equiv.refl J)*U.transpose.submatrix (Equiv.refl J) e
    rw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl J),Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl J)]
  rw [← Matrix.det_submatrix_equiv_self e (U*C*U.transpose),he]
  exact OrthogonalLikelihood.covariance_determinant _ _ h

theorem covariance_inverse (U : Matrix I J ℝ) (C : Matrix J J ℝ)
    (hU : U.transpose*U=1) (hUt : U*U.transpose=1) (hC : C.PosDef) :
    (U*C*U.transpose)⁻¹=U*C⁻¹*U.transpose := by
  have hCi : C*C⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  apply Matrix.inv_eq_right_inv
  calc
    _ = U*C*(U.transpose*U)*C⁻¹*U.transpose := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU,Matrix.mul_one,Matrix.mul_assoc U C C⁻¹,hCi,Matrix.mul_one,hUt]

/-- The actual GLS estimator commutes with the orthogonal change of basis. -/
theorem estimator_transform (U : Matrix I J ℝ) (C : Matrix J J ℝ) (X : Matrix J F ℝ)
    (hU : U.transpose*U=1) (hUt : U*U.transpose=1) (hC : C.PosDef) :
    estimator (U*X) (U*C*U.transpose)=estimator X C*U.transpose := by
  have hinfo : information (U*X) (U*C*U.transpose)=information X C := by
    rw [information,covariance_inverse U C hU hUt hC,Matrix.transpose_mul]
    calc
      _ = X.transpose*(U.transpose*U)*C⁻¹*(U.transpose*U)*X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,Matrix.mul_one]; rfl
  rw [estimator,hinfo,covariance_inverse U C hU hUt hC,Matrix.transpose_mul,estimator]
  calc
    _ = (information X C)⁻¹*X.transpose*(U.transpose*U)*C⁻¹*U.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU,Matrix.mul_one]

/-- The actual profiled ML objective is exactly invariant, including its
log determinant and fitted GLS residual. -/
theorem profiled_objective (U : Matrix I J ℝ) (C : Matrix J J ℝ) (X : Matrix J F ℝ)
    (hU : U.transpose*U=1) (hUt : U*U.transpose=1) (hC : C.PosDef) (y : J → ℝ) :
    profiledObjective (U*X) (U*C*U.transpose) (U *ᵥ y)=profiledObjective X C y := by
  have hb : estimator (U*X) (U*C*U.transpose) *ᵥ (U *ᵥ y)=estimator X C *ᵥ y := by
    rw [estimator_transform U C X hU hUt hC,Matrix.mulVec_mulVec,Matrix.mul_assoc,hU,Matrix.mul_one]
  have hr : U *ᵥ y-(U*X) *ᵥ (estimator (U*X) (U*C*U.transpose) *ᵥ (U *ᵥ y))=
      U *ᵥ (y-X *ᵥ (estimator X C *ᵥ y)) := by
    rw [hb]
    simp only [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [profiledObjective,hr,covariance_determinant U C hU hUt,covariance_inverse U C hU hUt hC]
  congr 1
  let v := y-X *ᵥ (estimator X C *ᵥ y)
  change (U *ᵥ v) ⬝ᵥ ((U*C⁻¹*U.transpose) *ᵥ (U *ᵥ v))=v ⬝ᵥ (C⁻¹ *ᵥ v)
  rw [dotProduct_comm (U *ᵥ v),← dotProduct_transpose_mulVec U v,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  have he : U.transpose*(U*C⁻¹*U.transpose*U)=C⁻¹ := by
    calc
      _ = (U.transpose*U)*C⁻¹*(U.transpose*U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.one_mul,Matrix.mul_one]
  rw [Matrix.mul_assoc U.transpose _ U,he]

/-- The same transformation preserves the complete-contrast REML objective. -/
theorem restricted_objective (U : Matrix I J ℝ) (C : Matrix J J ℝ) (E : Matrix J R ℝ)
    (hU : U.transpose*U=1) (hUt : U*U.transpose=1) (y : J → ℝ) :
    contrastObjective (U*E) (U*C*U.transpose) (U *ᵥ y)=contrastObjective E C y := by
  have hcov : contrastCovariance (U*E) (U*C*U.transpose)=contrastCovariance E C := by
    rw [contrastCovariance,Matrix.transpose_mul]
    calc
      _ = E.transpose*(U.transpose*U)*C*(U.transpose*U)*E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,Matrix.mul_one]; rfl
  have hy : (U*E).transpose *ᵥ (U *ᵥ y)=E.transpose *ᵥ y := by
    rw [Matrix.transpose_mul,Matrix.mulVec_mulVec,Matrix.mul_assoc,hU,Matrix.mul_one]
  rw [contrastObjective,hcov,hy]
  rfl

/-- Orthogonal coordinates transport the exact fixed-design residual projector. -/
theorem residual_transform (U : Matrix I J ℝ) (X : Matrix J F ℝ)
    (hU : U.transpose*U=1) (hUt : U*U.transpose=1) :
    U*GeneralProjection.residualMatrix X*U.transpose=GeneralProjection.residualMatrix (U*X) := by
  apply ProjectionGeometry.residual_unique
  · simp only [Matrix.transpose_mul,Matrix.transpose_transpose,
      GeneralProjection.residual_matrix_symmetric,Matrix.mul_assoc]
  · calc
      _ = U*(GeneralProjection.residualMatrix X)*(U.transpose*U)*X := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU,Matrix.mul_one,Matrix.mul_assoc,
        GeneralProjection.residual_matrix_annihilates,Matrix.mul_zero]
  · intro y
    obtain ⟨a,ha⟩ := ProjectionGeometry.residual_decomposition X (U.transpose *ᵥ y)
    refine ⟨a,?_⟩
    rw [← Matrix.mulVec_mulVec,ha,Matrix.mulVec_sub]
    simp only [Matrix.mulVec_mulVec,hUt,Matrix.one_mulVec,Matrix.mul_assoc]

/-- The transported REML contrasts are complete as well as orthonormal. -/
theorem contrast_basis_transform (U : Matrix I J ℝ) (X : Matrix J F ℝ) (E : Matrix J R ℝ)
    (hU : U.transpose*U=1) (hUt : U*U.transpose=1) (hE : E.transpose*E=1)
    (hspan : E*E.transpose=GeneralProjection.residualMatrix X) :
    (U*E).transpose*(U*E)=1 ∧
      (U*E)*(U*E).transpose=GeneralProjection.residualMatrix (U*X) := by
  constructor
  · rw [Matrix.transpose_mul]
    calc
      _ = E.transpose*(U.transpose*U)*E := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU,Matrix.mul_one,hE]
  · rw [Matrix.transpose_mul]
    calc
      _ = U*(E*E.transpose)*U.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hspan,residual_transform U X hU hUt]


end IsometricLikelihood
end ResidualProcesses

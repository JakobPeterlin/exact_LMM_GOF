import ResidualProcesses.REMLProjected

/-! Actual likelihood invariance under a complete orthogonal eigenbasis.
This transports diagonal calculations to observation coordinates without
assuming the desired objective identity. -/

open Matrix
set_option autoImplicit false

namespace ResidualProcesses
namespace OrthogonalLikelihood

open GLSProjections ProjectedLikelihood REMLProjected

variable {I F R : Type*} [Fintype I] [Fintype F] [Fintype R]
  [DecidableEq I] [DecidableEq F] [DecidableEq R]

theorem covariance_inverse (U C : Matrix I I ℝ) (hU : U.transpose*U=1) (hC : C.PosDef) :
    (U*C*U.transpose)⁻¹=U*C⁻¹*U.transpose := by
  have hUt : U*U.transpose=1 := mul_eq_one_comm.mp hU
  have hCi : C*C⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  apply Matrix.inv_eq_right_inv
  calc
    _ = U*C*(U.transpose*U)*C⁻¹*U.transpose := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU,Matrix.mul_one,Matrix.mul_assoc U C C⁻¹,hCi,Matrix.mul_one,hUt]

theorem covariance_determinant (U C : Matrix I I ℝ) (hU : U.transpose*U=1) :
    (U*C*U.transpose).det=C.det := by
  have hh := congrArg Matrix.det hU
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hh ⊢
  calc
    U.det*C.det*U.det=C.det*(U.det*U.det) := by ring
    _ = C.det := by rw [hh,mul_one]

/-- The actual GLS estimator commutes with the orthogonal change of basis. -/
theorem estimator_transform (U C : Matrix I I ℝ) (X : Matrix I F ℝ)
    (hU : U.transpose*U=1) (hC : C.PosDef) :
    estimator (U*X) (U*C*U.transpose)=estimator X C*U.transpose := by
  have hinfo : information (U*X) (U*C*U.transpose)=information X C := by
    rw [information,covariance_inverse U C hU hC,Matrix.transpose_mul]
    calc
      _ = X.transpose*(U.transpose*U)*C⁻¹*(U.transpose*U)*X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,Matrix.mul_one]; rfl
  rw [estimator,hinfo,covariance_inverse U C hU hC,Matrix.transpose_mul,estimator]
  calc
    _ = (information X C)⁻¹*X.transpose*(U.transpose*U)*C⁻¹*U.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU,Matrix.mul_one]

/-- The actual profiled ML objective is exactly invariant, including its
log determinant and fitted GLS residual. -/
theorem profiled_objective (U C : Matrix I I ℝ) (X : Matrix I F ℝ)
    (hU : U.transpose*U=1) (hC : C.PosDef) (y : I → ℝ) :
    profiledObjective (U*X) (U*C*U.transpose) (U *ᵥ y)=profiledObjective X C y := by
  have hb : estimator (U*X) (U*C*U.transpose) *ᵥ (U *ᵥ y)=estimator X C *ᵥ y := by
    rw [estimator_transform U C X hU hC,Matrix.mulVec_mulVec,Matrix.mul_assoc,hU,Matrix.mul_one]
  have hr : U *ᵥ y-(U*X) *ᵥ (estimator (U*X) (U*C*U.transpose) *ᵥ (U *ᵥ y))=
      U *ᵥ (y-X *ᵥ (estimator X C *ᵥ y)) := by
    rw [hb]
    simp only [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [profiledObjective,hr,covariance_determinant U C hU,covariance_inverse U C hU hC]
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
theorem restricted_objective (U C : Matrix I I ℝ) (E : Matrix I R ℝ)
    (hU : U.transpose*U=1) (y : I → ℝ) :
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
theorem residual_transform (U : Matrix I I ℝ) (X : Matrix I F ℝ)
    (hU : U.transpose*U=1) :
    U*GeneralProjection.residualMatrix X*U.transpose=GeneralProjection.residualMatrix (U*X) := by
  have hUt : U*U.transpose=1 := mul_eq_one_comm.mp hU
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
theorem contrast_basis_transform (U : Matrix I I ℝ) (X : Matrix I F ℝ) (E : Matrix I R ℝ)
    (hU : U.transpose*U=1) (hE : E.transpose*E=1)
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
      _ = _ := by rw [hspan,residual_transform U X hU]

/-- Changing a basis of the fixed-effect space does not change the actual
profiled likelihood. Candidate GLS fits prove both inequalities directly. -/
theorem fixed_space_profile {G : Type*} [Fintype G] [DecidableEq G]
    (X : Matrix I F ℝ) (Y : Matrix I G ℝ) (A : Matrix G F ℝ) (B : Matrix F G ℝ)
    (hXY : X=Y*A) (hYX : Y=X*B) (C : Matrix I I ℝ)
    (hC : C.PosDef) (hX : Function.Injective X.mulVec) (hY : Function.Injective Y.mulVec)
    (y : I → ℝ) : profiledObjective X C y=profiledObjective Y C y := by
  apply le_antisymm
  · have hh := gls_quadratic_minimum X C hX hC y (B *ᵥ (estimator Y C *ᵥ y))
    have he : X *ᵥ (B *ᵥ (estimator Y C *ᵥ y))=Y *ᵥ (estimator Y C *ᵥ y) := by
      rw [Matrix.mulVec_mulVec,← hYX]
    rw [he] at hh
    simpa only [profiledObjective,add_comm] using add_le_add_left hh (Real.log C.det)
  · have hh := gls_quadratic_minimum Y C hY hC y (A *ᵥ (estimator X C *ᵥ y))
    have he : Y *ᵥ (A *ᵥ (estimator X C *ᵥ y))=X *ᵥ (estimator X C *ᵥ y) := by
      rw [Matrix.mulVec_mulVec,← hXY]
    rw [he] at hh
    simpa only [profiledObjective,add_comm] using add_le_add_left hh (Real.log C.det)

/-- Reciprocal column representations give equality of the constructed
residual projectors, so complete REML contrasts transfer between fixed bases. -/
theorem fixed_space_residual {G : Type*} [Fintype G] [DecidableEq G]
    (X : Matrix I F ℝ) (Y : Matrix I G ℝ) (A : Matrix G F ℝ) (B : Matrix F G ℝ)
    (hXY : X=Y*A) (hYX : Y=X*B) :
    GeneralProjection.residualMatrix X=GeneralProjection.residualMatrix Y := by
  apply ProjectionGeometry.residual_unique
  · exact GeneralProjection.residual_matrix_symmetric X
  · rw [hYX,← Matrix.mul_assoc,GeneralProjection.residual_matrix_annihilates,Matrix.zero_mul]
  · intro y
    obtain ⟨a,ha⟩ := ProjectionGeometry.residual_decomposition X y
    refine ⟨A *ᵥ a,?_⟩
    rw [Matrix.mulVec_mulVec,← hXY,ha]

end OrthogonalLikelihood
end ResidualProcesses

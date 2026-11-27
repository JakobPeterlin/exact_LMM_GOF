import ResidualProcesses.ProjectorFixedSplit
import ResidualProcesses.GLSProjections

/-! GLS equals ordinary least squares whenever a positive working covariance
preserves the original fixed-effect space. The estimator identity is proved
for the actual matrices, rather than postulated for selected coefficients. -/
open Matrix
set_option autoImplicit false
namespace ResidualProcesses
namespace InvariantGLS
open GeneralProjection ProjectorFixedSplit GLSProjections
variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

/-- The usual least-squares hat matrix is the constructed orthogonal projector. -/
theorem ols_projection (X : Matrix I F ℝ) (hX : Function.Injective X.mulVec) :
    X*estimator X 1=fixedProjection X := by
  have hj : X*estimator X 1*X=X := by rw [Matrix.mul_assoc,estimator_left_inverse X 1 hX Matrix.PosDef.one,Matrix.mul_one]
  have hs : (X*estimator X 1).transpose=X*estimator X 1 := by
    simp only [estimator,information,inv_one,Matrix.mul_one,Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv,Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hh := penrose_residual_eq X (estimator X 1) hj hs
  rw [fixedProjection,← hh]
  abel

/-- The inverse preserves any space preserved by an invertible covariance. -/
theorem inverse_commutes (C Q : Matrix I I ℝ) (hC : C.PosDef) (hCQ : C*Q=Q*C) :
    C⁻¹*Q=Q*C⁻¹ := by
  have hl := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  have hr := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  calc
    _ = C⁻¹*Q*(C*C⁻¹) := by rw [hr,Matrix.mul_one]
    _ = C⁻¹*(Q*C)*C⁻¹ := by simp only [Matrix.mul_assoc]
    _ = C⁻¹*(C*Q)*C⁻¹ := by rw [hCQ]
    _ = Q*C⁻¹ := by rw [← Matrix.mul_assoc C⁻¹ C Q,hl,Matrix.one_mul]

/-- Covariance invariance of the actual fixed-column space gives the full
GLS coefficient matrix equality, not only equality of fitted projections. -/
theorem estimator_eq_ols (X : Matrix I F ℝ) (hX : Function.Injective X.mulVec)
    (C : Matrix I I ℝ) (hC : C.PosDef)
    (hCP : C*fixedProjection X=fixedProjection X*C) : estimator X C=estimator X 1 := by
  have hCQ : C*residualMatrix X=residualMatrix X*C := by
    have he : residualMatrix X=1-fixedProjection X := by unfold fixedProjection; abel
    rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,hCP]
  have hi := inverse_commutes C (residualMatrix X) hC hCQ
  have hx : X.transpose*residualMatrix X=0 := by
    simpa only [Matrix.transpose_mul,residual_matrix_symmetric,Matrix.transpose_zero] using
      congrArg Matrix.transpose (residual_matrix_annihilates X)
  have hz : estimator X C*residualMatrix X=0 := by
    rw [estimator,Matrix.mul_assoc,hi,← Matrix.mul_assoc,Matrix.mul_assoc _ X.transpose _,hx,Matrix.mul_zero,Matrix.zero_mul]
  have he : estimator X C*fixedProjection X=estimator X C := by
    rw [fixedProjection,Matrix.mul_sub,Matrix.mul_one,hz,sub_zero]
  calc
    _ = estimator X C*fixedProjection X := he.symm
    _ = estimator X C*(X*estimator X 1) := by rw [ols_projection X hX]
    _ = estimator X 1 := by rw [← Matrix.mul_assoc,estimator_left_inverse X C hX hC,Matrix.one_mul]
end InvariantGLS
end ResidualProcesses

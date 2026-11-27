import ResidualProcesses.ProjectorFixedSplit

/-! Identifying the constructed orthogonal projector from the actual scalar
Gram matrix of an unnormalised design. -/
open Matrix
set_option autoImplicit false
namespace ResidualProcesses
namespace ScaledGramProjection
open GeneralProjection ProjectorFixedSplit
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A positive scalar Gram matrix proves full column rank. -/
theorem injective (Z : Matrix I J ℝ) (c : ℝ) (hc : 0<c)
    (hG : Z.transpose*Z=c • 1) : Function.Injective Z.mulVec := by
  intro a b h
  have he := congrArg (fun y ↦ Z.transpose *ᵥ y) h
  simp only [Matrix.mulVec_mulVec,hG,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  exact (smul_right_injective _ hc.ne') he

/-- This is the orthogonal projector defined from the original column space. -/
theorem projection (Z : Matrix I J ℝ) (c : ℝ) (hc : 0<c)
    (hG : Z.transpose*Z=c • 1) : fixedProjection Z=c⁻¹ • (Z*Z.transpose) := by
  have hj : Z*(c⁻¹ • Z.transpose)*Z=Z := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,hG,Matrix.mul_smul,
      Matrix.mul_one,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  have hs : (Z*(c⁻¹ • Z.transpose)).transpose=Z*(c⁻¹ • Z.transpose) := by
    simp only [Matrix.mul_smul,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hr := penrose_residual_eq Z (c⁻¹ • Z.transpose) hj hs
  rw [fixedProjection,← hr,Matrix.mul_smul]
  abel

/-- Its rank is the exact number of original independent columns. -/
theorem rank (Z : Matrix I J ℝ) (c : ℝ) (hc : 0<c)
    (hG : Z.transpose*Z=c • 1) : (fixedProjection Z).rank=Fintype.card J :=
  fixed_rank Z (injective Z c hc hG)

/-- Multiplication by the unnormalised random-effect covariance is scalar
on the constructed fitted space. -/
theorem covariance (Z : Matrix I J ℝ) (c : ℝ) (hc : 0<c)
    (hG : Z.transpose*Z=c • 1) : Z*Z.transpose=c • fixedProjection Z := by
  rw [projection Z c hc hG,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
end ScaledGramProjection
end ResidualProcesses

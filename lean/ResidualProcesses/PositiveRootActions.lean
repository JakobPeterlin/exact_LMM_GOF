import ResidualProcesses.DiagnosticCovariance
import ResidualProcesses.InvariantGLS
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Principal-root actions on actual invariant fixed and contrast spaces. -/
open Matrix
open scoped MatrixOrder
set_option autoImplicit false
namespace ResidualProcesses
namespace PositiveRootActions
variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

/-- The principal square root acts by the positive root of an eigenvalue,
including on a multi-column invariant eigenspace. -/
theorem sqrt_action (C : Matrix I I ℝ) (hC : C.PosSemidef)
    (A : Matrix I F ℝ) (t : ℝ) (ht : 0 < t) (hCA : C*A=t • A) :
    CFC.sqrt C*A=Real.sqrt t • A := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hp : (CFC.sqrt C+Real.sqrt t • (1 : Matrix I I ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add (CFC.sqrt_nonneg C).posSemidef (Matrix.PosDef.one.smul hs)
  have he : (CFC.sqrt C+Real.sqrt t • (1 : Matrix I I ℝ))*(CFC.sqrt C*A-Real.sqrt t • A)=0 := by
    rw [Matrix.mul_sub,Matrix.add_mul,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.one_mul,
      ← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self C hC.nonneg,hCA,
      smul_smul,Real.mul_self_sqrt ht.le]
    abel
  have hi := congrArg (fun M : Matrix I F ℝ ↦ (CFC.sqrt C+Real.sqrt t • (1 : Matrix I I ℝ))⁻¹*M) he
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),Matrix.one_mul,Matrix.mul_zero] at hi
  exact sub_eq_zero.mp hi

/-- The actual inverse principal root has the reciprocal eigenvalue action. -/
theorem inverse_sqrt_action (C : Matrix I I ℝ) (hC : C.PosDef)
    (A : Matrix I F ℝ) (t : ℝ) (ht : 0 < t) (hCA : C*A=t • A) :
    (CFC.sqrt C)⁻¹*A=(Real.sqrt t)⁻¹ • A := by
  have hu : IsUnit (CFC.sqrt C) := (CFC.isUnit_sqrt_iff _ hC.posSemidef.nonneg).mpr hC.isUnit
  have hh := congrArg (fun M : Matrix I F ℝ ↦ (CFC.sqrt C)⁻¹*M) (sqrt_action C hC.posSemidef A t ht hCA)
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mul,Matrix.mul_smul] at hh
  have he := congrArg (fun M : Matrix I F ℝ ↦ (Real.sqrt t)⁻¹ • M) hh
  rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne',one_smul] at he
  exact he.symm

/-- Commutation is preserved by the principal root and its actual inverse. -/
theorem inverse_sqrt_commutes (C Q : Matrix I I ℝ) (hC : C.PosDef) (hCQ : C*Q=Q*C) :
    (CFC.sqrt C)⁻¹*Q=Q*(CFC.sqrt C)⁻¹ := by
  have hsq : CFC.sqrt C*Q=Q*CFC.sqrt C :=
    (show Commute C Q from hCQ).cfcₙ_nnreal NNReal.sqrt
  have hu : IsUnit (CFC.sqrt C) := (CFC.isUnit_sqrt_iff _ hC.posSemidef.nonneg).mpr hC.isUnit
  have hl := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hr := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  calc
    _ = (CFC.sqrt C)⁻¹*Q*(CFC.sqrt C*(CFC.sqrt C)⁻¹) := by rw [hr,Matrix.mul_one]
    _ = (CFC.sqrt C)⁻¹*(Q*CFC.sqrt C)*(CFC.sqrt C)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt C)⁻¹*(CFC.sqrt C*Q)*(CFC.sqrt C)⁻¹ := by rw [hsq]
    _ = Q*(CFC.sqrt C)⁻¹ := by rw [← Matrix.mul_assoc (CFC.sqrt C)⁻¹ (CFC.sqrt C) Q,hl,Matrix.one_mul]

/-- The inverse principal square root is symmetric. -/
theorem inverse_sqrt_symmetric (C : Matrix I I ℝ) :
    ((CFC.sqrt C)⁻¹).transpose=(CFC.sqrt C)⁻¹ := by
  have hs : (CFC.sqrt C).transpose=CFC.sqrt C := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg C).star_eq
  rw [Matrix.transpose_nonsing_inv,hs]

/-- Actual GLS=OLS implies commutation with the orthogonal residual.
This recovers covariance invariance from an established estimator identity. -/
theorem covariance_commutes_of_ols (D : Matrix I F ℝ) (hD : Function.Injective D.mulVec)
    (C : Matrix I I ℝ) (hC : C.PosDef)
    (hfit : GLSProjections.estimator D C=GLSProjections.estimator D 1) :
    C*GeneralProjection.residualMatrix D=GeneralProjection.residualMatrix D*C := by
  have hR : GLSProjections.residual D C=GeneralProjection.residualMatrix D := by
    rw [GLSProjections.residual,hfit,InvariantGLS.ols_projection D hD,ProjectorFixedSplit.fixedProjection]
    abel
  have hh := GLSCovariance.residual_covariance D C hD hC
  rw [hR,GeneralProjection.residual_matrix_symmetric] at hh
  have ht := congrArg Matrix.transpose hh
  have hCs : C.transpose=C := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  simp only [Matrix.transpose_mul,GeneralProjection.residual_matrix_symmetric,hCs,Matrix.mul_assoc] at ht
  exact ht.symm.trans (by simpa only [Matrix.mul_assoc] using hh)

/-- When actual GLS=OLS, the principal-root primary mark matrix is symmetric
and its left fixed-effect projection is zero. -/
theorem symmetric_diagnostic (D : Matrix I F ℝ) (hD : Function.Injective D.mulVec)
    (C : Matrix I I ℝ) (hC : C.PosDef)
    (hfit : GLSProjections.estimator D C=GLSProjections.estimator D 1) :
    let A := (CFC.sqrt C)⁻¹*GLSProjections.residual D C
    A.transpose=A ∧ D.transpose*A=0 := by
  intro A
  have hR : GLSProjections.residual D C=GeneralProjection.residualMatrix D := by
    rw [GLSProjections.residual,hfit,InvariantGLS.ols_projection D hD,ProjectorFixedSplit.fixedProjection]
    abel
  have hc := inverse_sqrt_commutes C _ hC (covariance_commutes_of_ols D hD C hC hfit)
  have hs : A.transpose=A := by
    dsimp [A]
    rw [hR,Matrix.transpose_mul,GeneralProjection.residual_matrix_symmetric,inverse_sqrt_symmetric,hc]
  refine ⟨hs,?_⟩
  have hz : A*D=0 := by
    dsimp [A]
    rw [hR,Matrix.mul_assoc,GeneralProjection.residual_matrix_annihilates,Matrix.mul_zero]
  simpa only [Matrix.transpose_mul,hs,Matrix.transpose_zero] using congrArg Matrix.transpose hz
end PositiveRootActions
end ResidualProcesses

import ResidualProcesses.BalancedIncidenceProjection
import ResidualProcesses.ProjectorFixedSplit
import ResidualProcesses.OrthogonalLikelihood

/-! The original intercept and within-group fixed columns determine their
actual fitted projector. Orthonormal eigenspace coordinates spanning that
projector therefore have the same fitted likelihood and complete contrasts. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedFixedSpace

open GeneralProjection ProjectionGeometry ProjectorFixedSplit BalancedIncidenceProjection

variable {I F J : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype J] [DecidableEq J]

noncomputable def intercept : Matrix I Unit ℝ := fun _ _ ↦ 1
noncomputable def design (X : Matrix I F ℝ) : Matrix I (Unit ⊕ F) ℝ := Matrix.fromCols intercept X

/-- The intercept's actual residual projection removes precisely the mean. -/
theorem intercept_residual (hn : 0 < Fintype.card I) :
    residualMatrix (intercept (I := I))=1-constant := by
  symm
  apply residual_unique
  · simp only [Matrix.transpose_sub,Matrix.transpose_one,constant_symmetric]
  · have hn0 : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h : (constant : Matrix I I ℝ)*(intercept : Matrix I Unit ℝ)=(intercept : Matrix I Unit ℝ) := by
      ext i j
      simp [constant,intercept,Matrix.mul_apply,mul_inv_cancel₀ hn0]
    rw [Matrix.sub_mul,Matrix.one_mul,h,sub_self]
  · intro y
    refine ⟨fun _ ↦ (Fintype.card I : ℝ)⁻¹*∑ i, y i,?_⟩
    ext i
    simp [intercept,constant,Matrix.mulVec, dotProduct,Matrix.sub_mulVec,Matrix.one_mulVec,Finset.mul_sum]

/-- Under the original mean-orthogonality condition, the fitted projection
is exactly the constant direction plus the within-column projection. -/
theorem design_projection (hn : 0 < Fintype.card I) (X : Matrix I F ℝ)
    (hX : (constant : Matrix I I ℝ)*X=0) :
    fixedProjection (design X)=constant+fixedProjection X := by
  have hx : residualMatrix (intercept (I := I))*X=X := by
    rw [intercept_residual hn,Matrix.sub_mul,Matrix.one_mul,hX,sub_zero]
  rw [fixedProjection,design,sequential_projection,hx,intercept_residual hn,fixedProjection]
  abel

/-- Every column annihilated by the actual residual projector has a genuine
coefficient representation in the original design. -/
theorem factor_through (X : Matrix I F ℝ) (Y : Matrix I J ℝ)
    (h : residualMatrix X*Y=0) : ∃ A : Matrix F J ℝ, X*A=Y := by
  have hc j : ∃ a : F → ℝ, X *ᵥ a=fun i ↦ Y i j := by
    obtain ⟨a,ha⟩ := residual_decomposition X (fun i ↦ Y i j)
    refine ⟨a,?_⟩
    have hz : residualMatrix X *ᵥ (fun i ↦ Y i j)=0 := by
      have hh := congrArg (fun M : Matrix I J ℝ ↦ fun i ↦ M i j) h
      exact hh
    simpa only [hz,sub_zero] using ha
  choose a ha using hc
  refine ⟨fun k j ↦ a j k,?_⟩
  ext i j
  exact congrFun (ha j) i

/-- An orthonormal basis spanning the original fitted projector is merely
a reparametrisation of the actual fixed effects, not a replacement model. -/
theorem fitted_representations (X : Matrix I F ℝ) (Y : Matrix I J ℝ)
    (hY : Y.transpose*Y=1) (hspan : Y*Y.transpose=fixedProjection X) :
    X=Y*(Y.transpose*X) ∧ ∃ A : Matrix F J ℝ, Y=X*A := by
  have hYY : fixedProjection X*Y=Y := by
    calc
      _ = (Y*Y.transpose)*Y := by rw [hspan]
      _ = Y := by rw [Matrix.mul_assoc,hY,Matrix.mul_one]
  constructor
  · rw [← Matrix.mul_assoc,hspan,fixed_design]
  · have hh : residualMatrix X*Y=0 := by
      rw [fixedProjection,Matrix.sub_mul,Matrix.one_mul] at hYY
      exact sub_eq_self.mp hYY
    obtain ⟨A,hA⟩ := factor_through X Y hh
    exact ⟨A,hA.symm⟩

/-- This identifies the original profiled likelihood in any constructed
orthonormal fitted basis, including the unnormalised original intercept. -/
theorem profiled_basis (X : Matrix I F ℝ) (Y : Matrix I J ℝ)
    (hX : Function.Injective X.mulVec) (hY : Y.transpose*Y=1)
    (hspan : Y*Y.transpose=fixedProjection X) (C : Matrix I I ℝ) (hC : C.PosDef) (y : I → ℝ) :
    ProjectedLikelihood.profiledObjective X C y=ProjectedLikelihood.profiledObjective Y C y := by
  obtain ⟨hXY,A,hYX⟩ := fitted_representations X Y hY hspan
  have hi : Function.Injective Y.mulVec := by
    intro a b h
    have hh := congrArg (fun v ↦ Y.transpose *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec,hY,Matrix.one_mulVec] using hh
  exact OrthogonalLikelihood.fixed_space_profile X Y (Y.transpose*X) A hXY hYX C hC hX hi y

/-- A complete residual contrast basis stays complete for the original
fixed columns whenever the fitted basis spans their actual projector. -/
theorem residual_basis (X : Matrix I F ℝ) (Y : Matrix I J ℝ)
    (hY : Y.transpose*Y=1) (hspan : Y*Y.transpose=fixedProjection X) :
    residualMatrix X=residualMatrix Y := by
  obtain ⟨hXY,A,hYX⟩ := fitted_representations X Y hY hspan
  exact OrthogonalLikelihood.fixed_space_residual X Y (Y.transpose*X) A hXY hYX

end BalancedFixedSpace
end ResidualProcesses

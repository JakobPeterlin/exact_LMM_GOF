import ResidualProcesses.ConditionalDiagnosticAssembly

/-! Original O marks reduce to the combined pure-error projection whenever
the random-design orthogonal projection preserves the fixed-design space.
This includes fixed directions split between the random-design space and
its orthogonal complement, without adding structural columns. -/

open Matrix
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace OrthogonalFixedSplit

open GeneralProjection ProjectionGeometry ProjectedLikelihood GLSProjections LMMOracle
  DiagnosticDecomposition DiagnosticCovariance

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- The covariance inverse fixes the original random-design residual space
on both sides, including singular random-effect covariance. -/
theorem inverse_fixes_original (Z : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    (relativeCovariance Z G)⁻¹*residualMatrix Z=residualMatrix Z ∧
    residualMatrix Z*(relativeCovariance Z G)⁻¹=residualMatrix Z := by
  let V := relativeCovariance Z G
  let Q := residualMatrix Z
  have hQV : Q*V=Q := by
    simp only [V,Q,relativeCovariance,contribution,Matrix.mul_add,Matrix.mul_one,
      ← Matrix.mul_assoc,residual_matrix_annihilates,Matrix.zero_mul,add_zero]
  have hVV : V*V⁻¹=1 := relative_covariance_inverse Z G hG
  have hQVi : Q*V⁻¹=Q := by
    calc
      _ = (Q*V)*V⁻¹ := by rw [hQV]
      _ = Q := by rw [Matrix.mul_assoc,hVV,Matrix.mul_one]
  have hVi : V⁻¹.transpose=V⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    exact congrArg Inv.inv (relative_covariance_symmetric Z G hG)
  have hViQ : V⁻¹*Q=Q := by
    simpa only [Matrix.transpose_mul,hVi,show Q.transpose=Q from residual_matrix_symmetric Z] using
      congrArg Matrix.transpose hQVi
  exact ⟨hViQ,hQVi⟩

set_option maxHeartbeats 1000000 in
/-- Invariance of the fixed space is enough; containment is not required.
The complete GLS residual and combined projector identity is derived. -/
theorem invariant_O_identity (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (hX : Function.Injective X.mulVec)
    (H : Matrix p p ℝ) (hH : residualMatrix Z*X=X*H) :
    diagnosticO Z X G=noiseProjection Z X := by
  let V := relativeCovariance Z G
  let Q := residualMatrix Z
  let I := information X V
  let B := X*I⁻¹*X.transpose
  have hQt : Q.transpose=Q := residual_matrix_symmetric Z
  have hV : V.PosDef := relative_covariance_posDef Z G hG
  have hI : I.PosDef := information_posDef X V hX hV
  have hiI : I⁻¹*I=1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hI.isUnit)
  have hIi : I*I⁻¹=1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hI.isUnit)
  obtain ⟨hViQ,hQVi⟩ := inverse_fixes_original Z G hG
  change V⁻¹*Q=Q at hViQ
  change Q*V⁻¹=Q at hQVi
  have hXt : H.transpose*X.transpose=X.transpose*Q := by
    simpa only [Matrix.transpose_mul,residual_matrix_symmetric] using (congrArg Matrix.transpose hH).symm
  have hIH : I*H=H.transpose*I := by
    change (X.transpose*V⁻¹*X)*H=H.transpose*(X.transpose*V⁻¹*X)
    calc
      _ = X.transpose*V⁻¹*(Q*X) := by rw [hH,Matrix.mul_assoc,Matrix.mul_assoc]
      _ = X.transpose*Q*X := by rw [Matrix.mul_assoc X.transpose,← Matrix.mul_assoc V⁻¹,hViQ,← Matrix.mul_assoc]
      _ = X.transpose*Q*V⁻¹*X := by rw [Matrix.mul_assoc X.transpose Q V⁻¹,hQVi]
      _ = (H.transpose*X.transpose)*V⁻¹*X := by rw [hXt]
      _ = H.transpose*(X.transpose*V⁻¹*X) := by simp only [Matrix.mul_assoc]
  have hHi : H*I⁻¹=I⁻¹*H.transpose := by
    calc
      _ = (I⁻¹*I)*H*I⁻¹ := by rw [hiI,Matrix.one_mul]
      _ = I⁻¹*(H.transpose*I)*I⁻¹ := by rw [Matrix.mul_assoc I⁻¹ I H,hIH]
      _ = I⁻¹*H.transpose := by rw [Matrix.mul_assoc,Matrix.mul_assoc,hIi,Matrix.mul_one]
  have hQB : Q*B=B*Q := by
    dsimp only [B]
    calc
      _ = (Q*X)*I⁻¹*X.transpose := by simp only [Matrix.mul_assoc]
      _ = X*(H*I⁻¹)*X.transpose := by rw [hH,Matrix.mul_assoc X H I⁻¹]
      _ = X*I⁻¹*(H.transpose*X.transpose) := by rw [hHi]; simp only [Matrix.mul_assoc]
      _ = X*I⁻¹*X.transpose*Q := by rw [hXt]; simp only [Matrix.mul_assoc]
  have hBt : B.transpose=B := by
    have hit : I⁻¹.transpose=I⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      exact congrArg Inv.inv (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hI.isHermitian.eq)
    simp only [B,Matrix.transpose_mul,Matrix.transpose_transpose,hit,Matrix.mul_assoc]
  have hA : diagnosticO Z X G=Q-B*Q := by
    change Q*(1-X*(I⁻¹*X.transpose*V⁻¹))=Q-B*Q
    rw [Matrix.mul_sub,Matrix.mul_one]
    have he : Q*(X*(I⁻¹*X.transpose*V⁻¹))=B*Q := by
      calc
        _ = (Q*B)*V⁻¹ := by simp only [B,Matrix.mul_assoc]
        _ = B*Q := by rw [hQB,Matrix.mul_assoc,hQVi]
    rw [he]
  have hAt : (diagnosticO Z X G).transpose=diagnosticO Z X G := by
    rw [hA,Matrix.transpose_sub,hQt,Matrix.transpose_mul,hQt,hBt,hQB]
  have hAZ : diagnosticO Z X G*Z=0 := by
    rw [hA,Matrix.sub_mul,Matrix.mul_assoc]
    simp only [Q,residual_matrix_annihilates,Matrix.mul_zero,sub_self]
  have hAX : diagnosticO Z X G*X=0 := by
    change (Q*(1-X*estimator X V))*X=0
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
      estimator_left_inverse X V hX hV,Matrix.mul_one,sub_self,Matrix.mul_zero]
  apply residual_unique (Matrix.fromCols Z X) _ hAt
  · rw [Matrix.mul_fromCols,hAZ,hAX,Matrix.fromCols_zero]
  · intro y
    obtain ⟨a,ha⟩ := residual_decomposition Z y
    refine ⟨Sum.elim a ((I⁻¹*X.transpose*Q) *ᵥ y),?_⟩
    rw [Matrix.fromCols_mulVec]
    simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr]
    rw [ha,hA,Matrix.sub_mulVec]
    have he : X *ᵥ ((I⁻¹*X.transpose*Q) *ᵥ y)=(B*Q) *ᵥ y := by
      simp only [B,Matrix.mulVec_mulVec,Matrix.mul_assoc]
    rw [he]
    abel

/-- Exact original primary mark identity under the orthogonal split. -/
theorem invariant_O_marks (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (hX : Function.Injective X.mulVec)
    (H : Matrix p p ℝ) (hH : residualMatrix Z*X=X*H) (scale : ℝ) (y : ι → ℝ) :
    scale⁻¹ • (diagnosticO Z X G *ᵥ y)=scale⁻¹ • (noiseProjection Z X *ᵥ y) := by
  rw [invariant_O_identity Z X G hG hX H hH]

/-- The implemented fitted-covariance/refitted Gaussian O reference is
also the combined projector under the same original-design split. -/
theorem invariant_O_reference (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (hX : Function.Injective X.mulVec)
    (H : Matrix p p ℝ) (hH : residualMatrix Z*X=X*H) :
    secondaryO Z X G=noiseProjection Z X := by
  have h := sqrt_fixes_combined Z X G hG
  have hs : (CFC.sqrt (relativeCovariance Z G)).transpose=CFC.sqrt (relativeCovariance Z G) := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (relativeCovariance Z G)).star_eq
  rw [secondaryO,invariant_O_identity Z X G hG hX H hH]
  simpa only [Matrix.transpose_mul,noiseProjection,residual_matrix_symmetric,hs] using
    congrArg Matrix.transpose h

end OrthogonalFixedSplit
end ResidualProcesses

import ResidualProcesses.OrthogonalBlockBasis

/-! Splitting a covariance eigenspace into its actual fitted fixed-column
space and its remaining error contrasts. The fixed projection is constructed
from the original design, not supplied as an abstract matrix. -/

open Matrix
set_option autoImplicit false

namespace ResidualProcesses
namespace ProjectorFixedSplit

open GeneralProjection ProjectionGeometry
variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

noncomputable def fixedProjection (X : Matrix I F ℝ) : Matrix I I ℝ := 1-residualMatrix X

theorem fixed_symmetric (X : Matrix I F ℝ) : (fixedProjection X).transpose=fixedProjection X := by
  simp only [fixedProjection,Matrix.transpose_sub,Matrix.transpose_one,residual_matrix_symmetric]

theorem fixed_idempotent (X : Matrix I F ℝ) : fixedProjection X*fixedProjection X=fixedProjection X := by
  simp only [fixedProjection,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,residual_matrix_idempotent]
  abel

theorem fixed_design (X : Matrix I F ℝ) : fixedProjection X*X=X := by
  simp only [fixedProjection,Matrix.sub_mul,Matrix.one_mul,residual_matrix_annihilates,sub_zero]

/-- Full rank of the actual fixed columns supplies their exact fitted degrees. -/
theorem fixed_rank (X : Matrix I F ℝ) (hX : Function.Injective X.mulVec) :
    (fixedProjection X).rank=Fintype.card F := by
  have hd := ContrastBasis.contrast_dimension X hX
  have ht : (residualMatrix X).trace=(Module.finrank ℝ (ContrastBasis.contrastSpace X) : ℝ) := by
    rw [← ContrastBasis.contrast_matrix_spans X,Matrix.trace_mul_comm,
      ContrastBasis.contrast_matrix_orthonormal,Matrix.trace_one,Fintype.card_fin]
  have hh := PredictionMatrices.projection_trace_rank _ (fixed_idempotent X)
  rw [fixedProjection,Matrix.trace_sub,Matrix.trace_one,ht] at hh
  have hd' : (Module.finrank ℝ (ContrastBasis.contrastSpace X) : ℝ)+(Fintype.card F : ℝ)=Fintype.card I := by
    exact_mod_cast hd
  have he : ((fixedProjection X).rank : ℝ)=(Fintype.card F : ℝ) := by
    dsimp only [fixedProjection]
    linarith
  exact_mod_cast he

/-- If the original fixed columns lie in an eigenspace, their constructed
projection lies in it on both sides. -/
theorem fixed_inside (R : Matrix I I ℝ) (hs : R.transpose=R) (X : Matrix I F ℝ) (hRX : R*X=X) :
    R*fixedProjection X=fixedProjection X ∧ fixedProjection X*R=fixedProjection X := by
  have ha : (1-R)*X=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hRX,sub_self]
  have hh := annihilator_fixes_residual X (1-R) ha
  have hz : (1-R)*fixedProjection X=0 := by
    rw [fixedProjection,Matrix.mul_sub,Matrix.mul_one,hh,sub_self]
  rw [Matrix.sub_mul,Matrix.one_mul] at hz
  have he : R*fixedProjection X=fixedProjection X := (sub_eq_zero.mp hz).symm
  refine ⟨he,?_⟩
  simpa only [Matrix.transpose_mul,hs,fixed_symmetric] using congrArg Matrix.transpose he

/-- Removing those fitted directions gives a genuine remaining error projection. -/
theorem remaining_projector (R : Matrix I I ℝ) (hs : R.transpose=R) (hi : R*R=R)
    (X : Matrix I F ℝ) (hRX : R*X=X) :
    (R-fixedProjection X).transpose=R-fixedProjection X ∧
      (R-fixedProjection X)*(R-fixedProjection X)=R-fixedProjection X := by
  obtain ⟨ha,hb⟩ := fixed_inside R hs X hRX
  constructor
  · simp only [Matrix.transpose_sub,hs,fixed_symmetric]
  · simp only [Matrix.sub_mul,Matrix.mul_sub,hi,ha,hb,fixed_idempotent]
    abel

/-- Fitted and remaining directions are exactly orthogonal. -/
theorem split_orthogonal (R : Matrix I I ℝ) (hs : R.transpose=R)
    (X : Matrix I F ℝ) (hRX : R*X=X) :
    fixedProjection X*(R-fixedProjection X)=0 ∧ (R-fixedProjection X)*fixedProjection X=0 := by
  obtain ⟨ha,hb⟩ := fixed_inside R hs X hRX
  simp only [Matrix.mul_sub,Matrix.sub_mul,ha,hb,fixed_idempotent,sub_self,and_self]

/-- The residual degrees remove exactly the actual fitted column count. -/
theorem remaining_rank (R : Matrix I I ℝ) (hs : R.transpose=R) (hi : R*R=R)
    (X : Matrix I F ℝ) (hRX : R*X=X) (hX : Function.Injective X.mulVec) :
    (R-fixedProjection X).rank+Fintype.card F=R.rank := by
  have hh := PredictionMatrices.projection_trace_rank _ (remaining_projector R hs hi X hRX).2
  rw [Matrix.trace_sub,PredictionMatrices.projection_trace_rank _ hi,
    PredictionMatrices.projection_trace_rank _ (fixed_idempotent X),fixed_rank X hX] at hh
  have he : (((R-fixedProjection X).rank+Fintype.card F : ℕ) : ℝ)=(R.rank : ℝ) := by
    rw [Nat.cast_add]
    linarith
  exact_mod_cast he

/-- Original covariance action is retained on both fitted and residual
pieces of the eigenspace. -/
theorem covariance_split (R : Matrix I I ℝ) (hs : R.transpose=R)
    (X : Matrix I F ℝ) (hRX : R*X=X) (C : Matrix I I ℝ) (t : ℝ) (hCR : C*R=t • R) :
    C*fixedProjection X=t • fixedProjection X ∧
      C*(R-fixedProjection X)=t • (R-fixedProjection X) := by
  have ha := (fixed_inside R hs X hRX).1
  have he : C*fixedProjection X=t • fixedProjection X := by
    calc
      _ = C*(R*fixedProjection X) := by rw [ha]
      _ = (C*R)*fixedProjection X := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hCR,Matrix.smul_mul,ha]
  exact ⟨he,by rw [Matrix.mul_sub,hCR,he,smul_sub]⟩

/-- Any other orthogonal eigenspace remains orthogonal to both pieces. -/
theorem orthogonal_split (R Q : Matrix I I ℝ) (hs : R.transpose=R)
    (X : Matrix I F ℝ) (hRX : R*X=X) (hQR : Q*R=0) :
    Q*fixedProjection X=0 ∧ Q*(R-fixedProjection X)=0 := by
  have ha := (fixed_inside R hs X hRX).1
  have he : Q*fixedProjection X=0 := by
    calc
      _ = Q*(R*fixedProjection X) := by rw [ha]
      _ = (Q*R)*fixedProjection X := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hQR,Matrix.zero_mul]
  exact ⟨he,by rw [Matrix.mul_sub,hQR,he,sub_self]⟩

end ProjectorFixedSplit
end ResidualProcesses

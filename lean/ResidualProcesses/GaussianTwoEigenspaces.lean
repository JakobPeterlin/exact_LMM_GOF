import ResidualProcesses.GaussianEigenspaceSampling

/-! Two standardized eigenspace coordinates and the complementary original
summary are jointly independent, derived from a single Gaussian observation
vector and covariance actions. -/
open Matrix MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace GaussianTwoEigenspaces
open OrthogonalBlockBasis GaussianEigenspaceSampling GaussianMatrixTransforms
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

/-- A covariance eigen-action on a projection is also its action on the
constructed basis. -/
theorem covariance_basis (Q C : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q)
    (lam : ℝ) (hCQ : C*Q=lam • Q) : C*basis Q=lam • basis Q := by
  calc
    _ = C*(Q*basis Q) := by rw [projector_basis Q hs hi]
    _ = _ := by rw [← Matrix.mul_assoc,hCQ,Matrix.smul_mul,projector_basis Q hs hi]

/-- Standardized coordinates on two original orthogonal covariance
blocks have zero cross-covariance. -/
theorem cross_covariance (E H C : Matrix I I ℝ)
    (he : E.transpose=E) (hei : E*E=E) (hh : H.transpose=H) (hhi : H*H=H)
    (ho : E*H=0) (a b : ℝ) (hc : C*H=b • H) :
    standardized E a*C*(standardized H b).transpose=0 := by
  simp only [standardized,Matrix.transpose_smul,Matrix.transpose_transpose,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,covariance_basis H C hh hhi b hc,
    Matrix.mul_smul,basis_orthogonal E H he hei hh hhi ho,smul_zero]

/-- The complementary original summary is orthogonal to both coordinate
blocks. No covariance bound or positive group component is needed. -/
theorem complement_cross (E H C : Matrix I I ℝ)
    (he : E.transpose=E) (hei : E*E=E) (hh : H.transpose=H) (hhi : H*H=H)
    (ho : E*H=0) (a b : ℝ) (hce : C*E=a • E) (hch : C*H=b • H) :
    (1-E-H)*C*(Matrix.fromRows (standardized E a) (standardized H b)).transpose=0 := by
  have hor : H*E=0 := by simpa only [Matrix.transpose_mul,he,hh,Matrix.transpose_zero] using congrArg Matrix.transpose ho
  have hME : (1-E-H)*E=0 := by rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,hei,hor,sub_self,sub_zero]
  have hMH : (1-E-H)*H=0 := by rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,ho,hhi,sub_zero,sub_self]
  have hbE : (1-E-H)*basis E=0 := by
    calc
      _ = (1-E-H)*(E*basis E) := by rw [projector_basis E he hei]
      _ = _ := by rw [← Matrix.mul_assoc,hME,Matrix.zero_mul]
  have hbH : (1-E-H)*basis H=0 := by
    calc
      _ = (1-E-H)*(H*basis H) := by rw [projector_basis H hh hhi]
      _ = _ := by rw [← Matrix.mul_assoc,hMH,Matrix.zero_mul]
  rw [Matrix.transpose_fromRows,Matrix.mul_fromCols]
  simp only [standardized,Matrix.transpose_smul,Matrix.transpose_transpose,Matrix.mul_smul,
    Matrix.mul_assoc,covariance_basis E C he hei a hce,covariance_basis H C hh hhi b hch,
    hbE,hbH,smul_zero,Matrix.fromCols_zero]

/-- The standardized block coordinate vectors are independent under the
original Gaussian sampling law. -/
theorem independent (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : Ω → I → ℝ) (hε : HasGaussianLaw ε P)
    (E H : Matrix I I ℝ) (he : E.transpose=E) (hei : E*E=E)
    (hh : H.transpose=H) (hhi : H*H=H) (ho : E*H=0)
    (a b : ℝ) (hc : covarianceMatrix ε P*H=b • H) :
    IndepFun (fun ω ↦ standardized E a *ᵥ ε ω) (fun ω ↦ standardized H b *ᵥ ε ω) P :=
  matrix_transforms_independent ε hε _ _ (cross_covariance E H _ he hei hh hhi ho a b hc)

/-- The original complementary summary is independent of the two-block
coordinate vector jointly, rather than merely pairwise. -/
theorem summary_independent (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : Ω → I → ℝ) (hε : HasGaussianLaw ε P)
    (E H : Matrix I I ℝ) (he : E.transpose=E) (hei : E*E=E)
    (hh : H.transpose=H) (hhi : H*H=H) (ho : E*H=0)
    (a b : ℝ) (hce : covarianceMatrix ε P*E=a • E) (hch : covarianceMatrix ε P*H=b • H) :
    IndepFun (fun ω ↦ (1-E-H) *ᵥ ε ω)
      (fun ω ↦ (standardized E a *ᵥ ε ω,standardized H b *ᵥ ε ω)) P := by
  have hi := matrix_transforms_independent ε hε (1-E-H)
    (Matrix.fromRows (standardized E a) (standardized H b))
    (complement_cross E H _ he hei hh hhi ho a b hce hch)
  have hm : Measurable (fun z : Fin (dimension E) ⊕ Fin (dimension H) → ℝ ↦
      (fun i ↦ z (Sum.inl i),fun j ↦ z (Sum.inr j))) := by fun_prop
  exact hi.comp measurable_id hm
end GaussianTwoEigenspaces
end ResidualProcesses

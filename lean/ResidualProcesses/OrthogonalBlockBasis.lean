import ResidualProcesses.ContrastBasis
import ResidualProcesses.PredictionMatrices

/-! A complete orthonormal coordinate matrix constructed from mutually
orthogonal projection blocks. This supplies actual eigenspace coordinates,
including zero-dimensional blocks, without assuming an eigenbasis. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace OrthogonalBlockBasis

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable abbrev dimension (P : Matrix I I ℝ) :=
  Module.finrank ℝ (ContrastBasis.contrastSpace (1-P))
noncomputable def basis (P : Matrix I I ℝ) : Matrix I (Fin (dimension P)) ℝ :=
  ContrastBasis.contrastMatrix (1-P)

/-- A symmetric idempotent is exactly the residual projector off its
complementary columns, so its basis can be constructed by the contrast API. -/
theorem projector_residual (P : Matrix I I ℝ) (hs : P.transpose=P) (hi : P*P=P) :
    P=GeneralProjection.residualMatrix (1-P) := by
  apply ProjectionGeometry.residual_unique
  · exact hs
  · rw [Matrix.mul_sub,Matrix.mul_one,hi,sub_self]
  · intro x
    refine ⟨x,?_⟩
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec]

theorem basis_orthonormal (P : Matrix I I ℝ) : (basis P).transpose*basis P=1 :=
  ContrastBasis.contrast_matrix_orthonormal _

theorem basis_spans (P : Matrix I I ℝ) (hs : P.transpose=P) (hi : P*P=P) :
    basis P*(basis P).transpose=P := by
  rw [basis,ContrastBasis.contrast_matrix_spans,← projector_residual P hs hi]

/-- The constructed coordinate count is the actual projector rank. -/
theorem dimension_rank (P : Matrix I I ℝ) (hs : P.transpose=P) (hi : P*P=P) :
    dimension P=P.rank := by
  have ht : (dimension P : ℝ)=(P.rank : ℝ) := by
    calc
      _ = ((basis P).transpose*basis P).trace := by rw [basis_orthonormal,Matrix.trace_one,Fintype.card_fin]
      _ = (basis P*(basis P).transpose).trace := Matrix.trace_mul_comm _ _
      _ = P.trace := congrArg Matrix.trace (basis_spans P hs hi)
      _ = _ := PredictionMatrices.projection_trace_rank P hi
  exact_mod_cast ht

theorem projector_basis (P : Matrix I I ℝ) (hs : P.transpose=P) (hi : P*P=P) : P*basis P=basis P := by
  calc
    _ = (basis P*(basis P).transpose)*basis P := congrArg (fun T ↦ T*basis P) (basis_spans P hs hi).symm
    _ = _ := by rw [Matrix.mul_assoc,basis_orthonormal,Matrix.mul_one]

/-- Distinct projection blocks give orthogonal constructed coordinate columns. -/
theorem basis_orthogonal (P Q : Matrix I I ℝ) (hs : P.transpose=P) (hi : P*P=P)
    (ht : Q.transpose=Q) (hj : Q*Q=Q) (ho : P*Q=0) :
    (basis P).transpose*basis Q=0 := by
  have hl : (basis P).transpose*P=(basis P).transpose := by
    simpa only [Matrix.transpose_mul,hs] using congrArg Matrix.transpose (projector_basis P hs hi)
  have hh := congrArg (fun T : Matrix I I ℝ ↦ (basis P).transpose*T*basis Q) ho
  rw [← Matrix.mul_assoc,hl,Matrix.mul_assoc,projector_basis Q ht hj,Matrix.mul_zero,Matrix.zero_mul] at hh
  exact hh

noncomputable def assembled (P : J → Matrix I I ℝ) : Matrix I ((j : J) × Fin (dimension (P j))) ℝ :=
  fun i a ↦ basis (P a.1) i a.2

/-- The original observation space is exhausted, not merely embedded into a
larger coordinate space. -/
theorem assembled_spans (P : J → Matrix I I ℝ) (hs : ∀ j, (P j).transpose=P j)
    (hi : ∀ j, P j*P j=P j) (hc : ∑ j, P j=1) :
    assembled P*(assembled P).transpose=1 := by
  calc
    _ = ∑ j, basis (P j)*(basis (P j)).transpose := by
      ext a b
      simp only [Matrix.mul_apply,assembled,Matrix.transpose_apply,Fintype.sum_sigma,Matrix.sum_apply]
    _ = ∑ j, P j := by simp only [basis_spans _ (hs _) (hi _)]
    _ = 1 := hc

/-- All constructed columns together are orthonormal, including across blocks. -/
theorem assembled_orthonormal (P : J → Matrix I I ℝ) (hs : ∀ j, (P j).transpose=P j)
    (hi : ∀ j, P j*P j=P j) (ho : ∀ j k, j≠k → P j*P k=0) :
    (assembled P).transpose*assembled P=1 := by
  ext a b
  rcases a with ⟨j,a⟩
  rcases b with ⟨k,b⟩
  by_cases hjk : j=k
  · subst k
    have hh := congrFun (congrFun (basis_orthonormal (P j)) a) b
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,assembled,Matrix.one_apply,Sigma.mk.inj_iff,
      heq_eq_eq,true_and] using hh
  · have hh := congrFun (congrFun (basis_orthogonal (P j) (P k) (hs j) (hi j) (hs k) (hi k) (ho j k hjk)) a) b
    have hab : (⟨j,a⟩ : (j : J) × Fin (dimension (P j)))≠⟨k,b⟩ := by
      intro h
      exact hjk (congrArg Sigma.fst h)
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,assembled,Matrix.zero_apply,Matrix.one_apply,if_neg hab] using hh

/-- Covariance action on the original projectors determines its actual
coordinate columns in the constructed basis. -/
theorem covariance_columns (P : J → Matrix I I ℝ) (hs : ∀ j, (P j).transpose=P j)
    (hi : ∀ j, P j*P j=P j) (C : Matrix I I ℝ) (lam : J → ℝ)
    (he : ∀ j, C*P j=lam j • P j) :
    C*assembled P=assembled P*Matrix.diagonal (fun a : (j : J) × Fin (dimension (P j)) ↦ lam a.1) := by
  ext i a
  have hh : C*basis (P a.1)=lam a.1 • basis (P a.1) := by
    calc
      _ = C*(P a.1*basis (P a.1)) := by rw [projector_basis _ (hs _) (hi _)]
      _ = (C*P a.1)*basis (P a.1) := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [he,Matrix.smul_mul,projector_basis _ (hs _) (hi _)]
  have hv := congrFun (congrFun hh i) a.2
  rw [Matrix.mul_diagonal]
  simpa only [Matrix.mul_apply,assembled,Matrix.smul_apply,smul_eq_mul,mul_comm] using hv

/-- The complete actual covariance diagonalization follows from the constructed
basis and covariance actions; no determinant identity is an assumption. -/
theorem covariance_diagonalization (P : J → Matrix I I ℝ) (hs : ∀ j, (P j).transpose=P j)
    (hi : ∀ j, P j*P j=P j) (hc : ∑ j, P j=1) (C : Matrix I I ℝ) (lam : J → ℝ)
    (he : ∀ j, C*P j=lam j • P j) :
    C=assembled P*Matrix.diagonal (fun a : (j : J) × Fin (dimension (P j)) ↦ lam a.1)*(assembled P).transpose := by
  rw [← covariance_columns P hs hi C lam he,Matrix.mul_assoc,assembled_spans P hs hi hc,Matrix.mul_one]

end OrthogonalBlockBasis
end ResidualProcesses

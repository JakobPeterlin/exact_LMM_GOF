import ResidualProcesses.OrthogonalBlockBasis
import ResidualProcesses.IsometricLikelihood
import ResidualProcesses.BalancedFixedSpace
import ResidualProcesses.DiagonalLikelihood

/-! Exact original ML and REML objectives from constructed projection blocks,
partitioned into fitted and error directions. The coordinate basis, covariance
diagonalization, fixed-space identification and completeness are all derived. -/

open Matrix Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ResidualProcesses
namespace PartitionedSpectralLikelihood

open OrthogonalBlockBasis
variable {I F R K : Type*} [Fintype I] [Fintype F] [Fintype R] [Fintype K]
  [DecidableEq I] [DecidableEq F] [DecidableEq R] [DecidableEq K]

noncomputable def fitted (P : F ⊕ R → Matrix I I ℝ) := assembled (fun f ↦ P (Sum.inl f))
noncomputable def errors (P : F ⊕ R → Matrix I I ℝ) := assembled (fun r ↦ P (Sum.inr r))
noncomputable def coordinates (P : F ⊕ R → Matrix I I ℝ) := Matrix.fromCols (fitted P) (errors P)
noncomputable def coordEquiv (P : F ⊕ R → Matrix I I ℝ) :=
  (Equiv.sumSigmaDistrib (fun j ↦ Fin (dimension (P j)))).symm

/-- Partitioning only reindexes the constructed complete eigenbasis. -/
theorem coordinate_reindex (P : F ⊕ R → Matrix I I ℝ) :
    coordinates P=(assembled P).submatrix id (coordEquiv P) := by
  ext i a
  rcases a with ⟨j,a⟩ | ⟨j,a⟩ <;> rfl

/-- The actual Gram matrix of any subset of projection blocks is their sum. -/
theorem assembled_projection {J : Type*} [Fintype J] [DecidableEq J]
    (P : J → Matrix I I ℝ) (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j) :
    assembled P*(assembled P).transpose=∑ j, P j := by
  calc
    _ = ∑ j, basis (P j)*(basis (P j)).transpose := by
      ext a b
      simp only [Matrix.mul_apply,assembled,Matrix.transpose_apply,Fintype.sum_sigma,Matrix.sum_apply]
    _ = _ := by simp only [basis_spans _ (hs _) (hi _)]

/-- Both inverse identities hold for the original observation-to-coordinate matrix. -/
theorem coordinate_orthogonal (P : F ⊕ R → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (hc : ∑ j, P j=1) :
    (coordinates P).transpose*coordinates P=1 ∧ coordinates P*(coordinates P).transpose=1 := by
  rw [coordinate_reindex,Matrix.transpose_submatrix]
  constructor
  · change (assembled P).transpose.submatrix (coordEquiv P) (Equiv.refl I)*
      (assembled P).submatrix (Equiv.refl I) (coordEquiv P)=1
    rw [Matrix.submatrix_mul_equiv,assembled_orthonormal P hs hi ho,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,assembled_spans P hs hi hc,Matrix.submatrix_id_id]

/-- The exact covariance in original observations is diagonalized in the
partitioned basis, with the fitted-coordinate variances retained. -/
theorem covariance_diagonalization (P : F ⊕ R → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j) (hc : ∑ j, P j=1)
    (C : Matrix I I ℝ) (lam : F ⊕ R → ℝ) (he : ∀ j, C*P j=lam j • P j) :
    C=coordinates P*DiagonalLikelihood.covariance
      (fun a : (j : F) × Fin (dimension (P (Sum.inl j))) ↦ lam (Sum.inl a.1))
      (fun a : (j : R) × Fin (dimension (P (Sum.inr j))) ↦ lam (Sum.inr a.1))*(coordinates P).transpose := by
  let e := coordEquiv P
  have hd : DiagonalLikelihood.covariance
      (fun a : (j : F) × Fin (dimension (P (Sum.inl j))) ↦ lam (Sum.inl a.1))
      (fun a : (j : R) × Fin (dimension (P (Sum.inr j))) ↦ lam (Sum.inr a.1))=
      (Matrix.diagonal (fun a : (j : F ⊕ R) × Fin (dimension (P j)) ↦ lam a.1)).submatrix e e := by
    rw [Matrix.submatrix_diagonal_equiv]
    congr 1
    funext a
    cases a <;> rfl
  rw [coordinate_reindex,Matrix.transpose_submatrix,hd]
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  exact OrthogonalBlockBasis.covariance_diagonalization P hs hi hc C lam he

/-- Positive coordinate variances make the original covariance positive definite;
no extra fitted-covariance positivity conclusion is postulated. -/
theorem covariance_positive (P : F ⊕ R → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (hc : ∑ j, P j=1)
    (C : Matrix I I ℝ) (lam : F ⊕ R → ℝ) (hlam : ∀ j, 0 < lam j)
    (he : ∀ j, C*P j=lam j • P j) : C.PosDef := by
  have hU := (coordinate_orthogonal P hs hi ho hc).2
  have hinj : Function.Injective (coordinates P).transpose.mulVec := by
    intro x y h
    have hh := congrArg (fun v ↦ coordinates P *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec] using hh
  have hd : (DiagonalLikelihood.covariance
      (fun a : (j : F) × Fin (dimension (P (Sum.inl j))) ↦ lam (Sum.inl a.1))
      (fun a : (j : R) × Fin (dimension (P (Sum.inr j))) ↦ lam (Sum.inr a.1))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro a
    cases a with
    | inl a => exact hlam _
    | inr a => exact hlam _
  have hh := hd.conjTranspose_mul_mul_same hinj
  rw [covariance_diagonalization P hs hi hc C lam he]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using hh

/-- The error basis is complete for the actual fixed columns. -/
theorem actual_contrasts (P : F ⊕ R → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (hc : ∑ j, P j=1)
    (X : Matrix I K ℝ) (hX : (∑ j, P (Sum.inl j))=ProjectorFixedSplit.fixedProjection X) :
    (errors P).transpose*errors P=1 ∧ errors P*(errors P).transpose=GeneralProjection.residualMatrix X := by
  constructor
  · exact assembled_orthonormal _ (fun j ↦ hs _) (fun j ↦ hi _) (fun j k h ↦ ho _ _ (by simpa using h))
  · rw [errors,assembled_projection _ (fun j ↦ hs _) (fun j ↦ hi _)]
    rw [Fintype.sum_sum_type,hX,ProjectorFixedSplit.fixedProjection] at hc
    exact (eq_sub_of_add_eq' hc).trans (by abel)

/-- Each retained residual eigenspace annihilates the original fixed
columns, as a consequence of the complete block partition and fixed span. -/
theorem error_block_annihilates (P : F ⊕ R → Matrix I I ℝ)
    (ho : ∀ j k, j≠k → P j*P k=0)
    (X : Matrix I K ℝ) (hX : (∑ j, P (Sum.inl j))=ProjectorFixedSplit.fixedProjection X) (r : R) :
    P (Sum.inr r)*X=0 := by
  have hz : P (Sum.inr r)*ProjectorFixedSplit.fixedProjection X=0 := by
    rw [← hX,Matrix.mul_sum]
    simp only [ho _ _ (Sum.inr_ne_inl),Finset.sum_const_zero]
  calc
    _ = P (Sum.inr r)*(ProjectorFixedSplit.fixedProjection X*X) := by rw [ProjectorFixedSplit.fixed_design]
    _ = 0 := by rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]

/-- Original-observation profiled ML equals the block log determinant plus
complete error-coordinate energies. This includes fitted-block log terms. -/
theorem actual_ml (P : F ⊕ R → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (hc : ∑ j, P j=1)
    (X : Matrix I K ℝ) (hXi : Function.Injective X.mulVec)
    (hX : (∑ j, P (Sum.inl j))=ProjectorFixedSplit.fixedProjection X)
    (C : Matrix I I ℝ) (lam : F ⊕ R → ℝ) (hlam : ∀ j, 0 < lam j)
    (he : ∀ j, C*P j=lam j • P j) (y : I → ℝ) :
    ProjectedLikelihood.profiledObjective X C y=
      (∑ j : F, (dimension (P (Sum.inl j)) : ℝ)*Real.log (lam (Sum.inl j)))+
      (∑ j : R, ((dimension (P (Sum.inr j)) : ℝ)*Real.log (lam (Sum.inr j))+
        ((∑ a, (((basis (P (Sum.inr j))).transpose *ᵥ y) a)^2) / lam (Sum.inr j)))) := by
  obtain ⟨hU,hUt⟩ := coordinate_orthogonal P hs hi ho hc
  have hY : (fitted P).transpose*fitted P=1 :=
    assembled_orthonormal _ (fun j ↦ hs _) (fun j ↦ hi _) (fun j k h ↦ ho _ _ (by simpa using h))
  have hYs : fitted P*(fitted P).transpose=ProjectorFixedSplit.fixedProjection X :=
    (assembled_projection _ (fun j ↦ hs _) (fun j ↦ hi _)).trans hX
  rw [BalancedFixedSpace.profiled_basis X (fitted P) hXi hY hYs C
    (covariance_positive P hs hi ho hc C lam hlam he) y]
  let D := DiagonalLikelihood.covariance
    (fun a : (j : F) × Fin (dimension (P (Sum.inl j))) ↦ lam (Sum.inl a.1))
    (fun a : (j : R) × Fin (dimension (P (Sum.inr j))) ↦ lam (Sum.inr a.1))
  have hD : D.PosDef := by
    apply Matrix.PosDef.diagonal
    intro a
    cases a <;> exact hlam _
  have hfit : coordinates P*(DiagonalLikelihood.fixedDesign (F := ((j : F) × Fin (dimension (P (Sum.inl j))))) (R := ((j : R) × Fin (dimension (P (Sum.inr j))))))=fitted P := by
    simp only [coordinates,DiagonalLikelihood.fixedDesign,Matrix.fromCols_mul_fromRows,
      Matrix.mul_one,Matrix.mul_zero,add_zero]
  have hh := IsometricLikelihood.profiled_objective (coordinates P) D DiagonalLikelihood.fixedDesign
    hU hUt hD ((coordinates P).transpose *ᵥ y)
  rw [hfit,Matrix.mulVec_mulVec,hUt,Matrix.one_mulVec,
    ← covariance_diagonalization P hs hi hc C lam he] at hh
  rw [hh,DiagonalLikelihood.profiled_objective _ _ (fun a ↦ hlam _) (fun a ↦ hlam _)]
  simp only [Fintype.sum_sigma,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
  rfl

/-- Original-observation REML in the complete constructed contrasts deletes
exactly the fitted-block logarithms. -/
theorem actual_reml (P : F ⊕ R → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (hc : ∑ j, P j=1)
    (C : Matrix I I ℝ) (lam : F ⊕ R → ℝ) (hlam : ∀ j, 0 < lam j)
    (he : ∀ j, C*P j=lam j • P j) (y : I → ℝ) :
    REMLProjected.contrastObjective (errors P) C y=
      ∑ j : R, ((dimension (P (Sum.inr j)) : ℝ)*Real.log (lam (Sum.inr j))+
        ((∑ a, (((basis (P (Sum.inr j))).transpose *ᵥ y) a)^2) / lam (Sum.inr j))) := by
  obtain ⟨hU,hUt⟩ := coordinate_orthogonal P hs hi ho hc
  let D := DiagonalLikelihood.covariance
    (fun a : (j : F) × Fin (dimension (P (Sum.inl j))) ↦ lam (Sum.inl a.1))
    (fun a : (j : R) × Fin (dimension (P (Sum.inr j))) ↦ lam (Sum.inr a.1))
  have herrors : coordinates P*(DiagonalLikelihood.contrasts (F := ((j : F) × Fin (dimension (P (Sum.inl j))))) (R := ((j : R) × Fin (dimension (P (Sum.inr j))))))=errors P := by
    simp only [coordinates,DiagonalLikelihood.contrasts,Matrix.fromCols_mul_fromRows,
      Matrix.mul_one,Matrix.mul_zero,zero_add]
  have hh := IsometricLikelihood.restricted_objective (coordinates P) D DiagonalLikelihood.contrasts
    hU hUt ((coordinates P).transpose *ᵥ y)
  rw [herrors,Matrix.mulVec_mulVec,hUt,Matrix.one_mulVec,
    ← covariance_diagonalization P hs hi hc C lam he] at hh
  rw [hh,DiagonalLikelihood.restricted_objective _ _ (fun a ↦ hlam _)]
  simp only [Fintype.sum_sigma,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
  rfl

end PartitionedSpectralLikelihood
end ResidualProcesses

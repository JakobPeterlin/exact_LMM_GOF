import ResidualProcesses.OmittedSlopeGeometry

/-! Sampling identities under (OS) from the original centered Gaussian
observation law and native covariance. Projected score distributions and
independence are conclusions, not sampling premises. -/
open Matrix MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeSampling
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry
open GaussianEigenspaceSampling GaussianMatrixTransforms OrthogonalBlockBasis
open PredictionMatrices RandomLMMKernels

/-- Coordinate energy is exactly the energy of the original projection. -/
theorem projection_energy {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q) (y : I → ℝ) :
    sqNorm (Q *ᵥ y)=sqNorm ((basis Q).transpose *ᵥ y) := by
  calc
    _ = y ⬝ᵥ (Q *ᵥ y) := by
      rw [sqNorm_eq_dot,← dotProduct_transpose_mulVec,hs,Matrix.mulVec_mulVec,hi]
    _ = _ := by
      symm
      rw [sqNorm_eq_dot,← dotProduct_transpose_mulVec,Matrix.transpose_transpose,
        Matrix.mulVec_mulVec,basis_spans Q hs hi]


variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

/-- Both native residual blocks have their stated scaled product-Gaussian
energy laws, after removal of the actual mean. -/
theorem block_sampling (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (ε : Ω → Obs m rep → ℝ) (hmε : Measurable ε) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m rep x l t u tau)
    (beta : Unit ⊕ Unit → ℝ) :
    let lam := t+tau*slopeScale m rep x l
    let y := fun ω ↦ BalancedFixedSpace.design (within m rep x) *ᵥ beta+ε ω
    IdentDistrib (fun ω ↦ standardized (E m rep x l) lam *ᵥ ε ω)
      id P (standardNormalLaw (Fin (dimension (E m rep x l)))) ∧
    IdentDistrib (fun ω ↦ standardized (H m rep x l) t *ᵥ ε ω)
      id P (standardNormalLaw (Fin (dimension (H m rep x l)))) ∧
    (∀ ω, sqNorm (E m rep x l *ᵥ y ω)=lam*sqNorm (standardized (E m rep x l) lam *ᵥ ε ω)) ∧
    (∀ ω, sqNorm (H m rep x l *ᵥ y ω)=t*sqNorm (standardized (H m rep x l) t *ᵥ ε ω)) := by
  dsimp only
  have he := E_projector m rep x l
  have hh := H_projector m hm rep hrep x hx l
  have hmu := mean_annihilated m hm rep hrep x hx l
  have hc := covariance_actions m hm rep hrep x hx hx2 l t u tau
  have hlam : 0 < t+tau*slopeScale m rep x l :=
    ht.trans_le (le_add_of_nonneg_right (mul_nonneg htau (slopeScale_positive m hm rep x hx2 l).le))
  refine ⟨standardized_law P ε hmε hε hmean _ he.1 he.2 _ hlam (by rw [hcov]; exact hc.1),
    standardized_law P ε hmε hε hmean _ hh.1 hh.2 _ ht (by rw [hcov]; exact hc.2),?_,?_⟩
  · intro ω
    rw [projection_energy _ he.1 he.2,mean_removed _ he.1 he.2 _ hmu.1 beta]
    exact coordinate_energy _ _ hlam (ε ω)
  · intro ω
    rw [projection_energy _ hh.1 hh.2,mean_removed _ hh.1 hh.2 _ hmu.2 beta]
    exact coordinate_energy _ _ ht (ε ω)

/-- The complete two residual vectors are independent on the original
probability space, by Gaussianity and the derived zero cross-covariance. -/
theorem blocks_independent (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ)
    (ε : Ω → Obs m rep → ℝ) (hε : HasGaussianLaw ε P)
    (hcov : covarianceMatrix ε P=trueCovariance m rep x l t u tau) :
    IndepFun (fun ω ↦ E m rep x l *ᵥ ε ω) (fun ω ↦ H m rep x l *ᵥ ε ω) P := by
  apply matrix_transforms_independent ε hε
  rw [(H_projector m hm rep hrep x hx l).1,hcov,Matrix.mul_assoc,
    (covariance_actions m hm rep hrep x hx hx2 l t u tau).2,Matrix.mul_smul,
    orthogonal m hm rep hrep x hx l,smul_zero]

/-- Their original observed energies, including the fixed mean, are independent. -/
theorem energies_independent (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ)
    (ε : Ω → Obs m rep → ℝ) (hε : HasGaussianLaw ε P)
    (hcov : covarianceMatrix ε P=trueCovariance m rep x l t u tau)
    (beta : Unit ⊕ Unit → ℝ) :
    let y := fun ω ↦ BalancedFixedSpace.design (within m rep x) *ᵥ beta+ε ω
    IndepFun (fun ω ↦ sqNorm (E m rep x l *ᵥ y ω)) (fun ω ↦ sqNorm (H m rep x l *ᵥ y ω)) P := by
  dsimp only
  have hmu := mean_annihilated m hm rep hrep x hx l
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hmu.1,hmu.2,Matrix.zero_mulVec,zero_add]
  exact (blocks_independent P m hm rep hrep x hx hx2 l t u tau ε hε hcov).comp
    (show Measurable (sqNorm (ι := Obs m rep)) from by unfold sqNorm; fun_prop)
    (show Measurable (sqNorm (ι := Obs m rep)) from by unfold sqNorm; fun_prop)

/-- The actual intercept-model residual energy is the sum of the omitted
slope and pure-error energies for every data vector. -/
theorem residual_energy (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) (y : Obs m rep → ℝ) :
    sqNorm (R m rep x *ᵥ y)=sqNorm (E m rep x l *ᵥ y)+sqNorm (H m rep x l *ᵥ y) := by
  have he := E_projector m rep x l
  have hh := H_projector m hm rep hrep x hx l
  have ho := orthogonal m hm rep hrep x hx l
  have hz : (E m rep x l *ᵥ y) ⬝ᵥ (H m rep x l *ᵥ y)=0 := by
    rw [← dotProduct_transpose_mulVec,hh.1,Matrix.mulVec_mulVec]
    have hor : H m rep x l*E m rep x l=0 := by
      simpa only [Matrix.transpose_mul,he.1,hh.1,Matrix.transpose_zero] using congrArg Matrix.transpose ho
    rw [hor,Matrix.zero_mulVec,dotProduct_zero]
  rw [decomposition m rep x l,Matrix.add_mulVec,sqNorm_eq_dot,dotProduct_add,add_dotProduct,add_dotProduct,
    hz,dotProduct_comm (H m rep x l *ᵥ y) (E m rep x l *ᵥ y),hz,add_zero,zero_add,
    ← sqNorm_eq_dot,← sqNorm_eq_dot]

end OmittedSlopeSampling
end ResidualProcesses

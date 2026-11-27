import ResidualProcesses.OrthogonalBlockBasis
import ResidualProcesses.GaussianSubspaces

/-! Sampling laws and energies of constructed covariance eigenspaces.
The standardized product Gaussian law is derived from the original centered
Gaussian response and covariance action, not assumed for projected scores. -/

open MeasureTheory ProbabilityTheory Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace GaussianEigenspaceSampling

open OrthogonalBlockBasis GaussianMatrixTransforms RandomLMMKernels PredictionMatrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Actual covariance action on a projector determines the covariance of
its constructed orthonormal coordinates. -/
theorem coordinate_covariance (Q C : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q)
    (lam : ℝ) (hCQ : C*Q=lam • Q) :
    (basis Q).transpose*C*basis Q=lam • (1 : Matrix (Fin (dimension Q)) (Fin (dimension Q)) ℝ) := by
  have he : C*basis Q=lam • basis Q := by
    calc
      _ = C*(Q*basis Q) := by rw [projector_basis Q hs hi]
      _ = (C*Q)*basis Q := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hCQ,Matrix.smul_mul,projector_basis Q hs hi]
  rw [Matrix.mul_assoc,he,Matrix.mul_smul,basis_orthonormal]

noncomputable def standardized (Q : Matrix I I ℝ) (lam : ℝ) : Matrix (Fin (dimension Q)) I ℝ :=
  (Real.sqrt lam)⁻¹ • (basis Q).transpose

/-- Normalizing the original projected coordinates gives the identity covariance. -/
theorem standardized_covariance (Q C : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q)
    (lam : ℝ) (hlam : 0 < lam) (hCQ : C*Q=lam • Q) :
    standardized Q lam*C*(standardized Q lam).transpose=1 := by
  have ht : (Real.sqrt lam)⁻¹*((Real.sqrt lam)⁻¹*lam)=1 := by
    have hh := Real.sq_sqrt hlam.le
    have hp := (Real.sqrt_pos.mpr hlam).ne'
    field_simp
    nlinarith
  simp only [standardized,Matrix.transpose_smul,Matrix.transpose_transpose,Matrix.smul_mul,
    Matrix.mul_smul,coordinate_covariance Q C hs hi lam hCQ,smul_smul,ht,one_smul]

/-- The standardized coordinates have the full product standard-normal law.
The premise is the Gaussian law of the original observation vector. -/
theorem standardized_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → I → ℝ)
    (hmR : Measurable R) (hR : HasGaussianLaw R P) (hmean : ∀ i, (∫ ω, R ω i ∂P)=0)
    (Q : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q)
    (lam : ℝ) (hlam : 0 < lam) (hCQ : covarianceMatrix R P*Q=lam • Q) :
    IdentDistrib (fun ω ↦ standardized Q lam *ᵥ R ω) id P (standardNormalLaw (Fin (dimension Q))) := by
  have hh := matrix_factor_law R hmR hR hmean (standardized Q lam)
    (1 : Matrix (Fin (dimension Q)) (Fin (dimension Q)) ℝ)
    (fun i (z : Fin (dimension Q) → ℝ) ↦ z i) (fun i ↦ measurable_pi_apply i)
    (standard_normal_independent _) standard_normal_coordinate_law
    (by rw [standardized_covariance Q _ hs hi lam hlam hCQ,Matrix.transpose_one,Matrix.one_mul])
  simp only [Matrix.one_mulVec] at hh
  convert hh using 1
  rfl

/-- The unstandardized energy is exactly its eigenvalue times Gaussian
coordinate energy, including arbitrarily small positive eigenvalues. -/
theorem coordinate_energy (Q : Matrix I I ℝ) (lam : ℝ) (hlam : 0 < lam) (r : I → ℝ) :
    sqNorm ((basis Q).transpose *ᵥ r)=lam*sqNorm (standardized Q lam *ᵥ r) := by
  rw [standardized,Matrix.smul_mulVec,sqNorm_smul]
  have hh := Real.sq_sqrt hlam.le
  have hp := (Real.sqrt_pos.mpr hlam).ne'
  have he : lam*((Real.sqrt lam)⁻¹)^2=1 := by rw [inv_pow,hh,mul_inv_cancel₀ hlam.ne']
  rw [← mul_assoc,he,one_mul]

/-- An original fixed mean contributes no score in a genuinely residual
projection block; this is a derived identity of the constructed basis. -/
theorem mean_removed {F : Type*} [Fintype F] [DecidableEq F]
    (Q : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q) (X : Matrix I F ℝ)
    (hX : Q*X=0) (b : F → ℝ) (r : I → ℝ) :
    (basis Q).transpose *ᵥ (X *ᵥ b+r)=(basis Q).transpose *ᵥ r := by
  have he : (basis Q).transpose*Q=(basis Q).transpose := by
    simpa only [Matrix.transpose_mul,hs] using congrArg Matrix.transpose (projector_basis Q hs hi)
  have hh : (basis Q).transpose*X=0 := by
    calc
      _ = ((basis Q).transpose*Q)*X := by rw [he]
      _ = 0 := by rw [Matrix.mul_assoc,hX,Matrix.mul_zero]
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,hh,Matrix.zero_mulVec,zero_add]


/-- Relative residual energy concentrates from the original Gaussian
sampling law and increasing constructed eigenspace dimension. -/
theorem energy_concentration {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (R : (n : ℕ) → Ω → I n → ℝ) (hmR : ∀ n, Measurable (R n))
    (hR : ∀ n, HasGaussianLaw (R n) (P n))
    (hmean : ∀ n i, (∫ ω, R n ω i ∂P n)=0)
    (Q : (n : ℕ) → Matrix (I n) (I n) ℝ)
    (hs : ∀ n, (Q n).transpose=Q n) (hi : ∀ n, Q n*Q n=Q n)
    (lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (hCQ : ∀ n, covarianceMatrix (R n) (P n)*Q n=lam n • Q n)
    (hd : ∀ n, dimension (Q n) ≠ 0)
    (hdlim : Filter.Tendsto (fun n ↦ dimension (Q n)) Filter.atTop Filter.atTop) :
    LikelihoodPrediction.Converges P
      (fun n ω ↦ sqNorm ((basis (Q n)).transpose *ᵥ R n ω)/((dimension (Q n) : ℝ)*lam n)) 1 := by
  have hh := ProjectedMoments.normal_energy_converges P (fun n ↦ dimension (Q n)) hd hdlim
    (fun n ω ↦ standardized (Q n) (lam n) *ᵥ R n ω)
    (fun n ↦ standardized_law (P n) (R n) (hmR n) (hR n) (hmean n) (Q n) (hs n) (hi n) (lam n) (hlam n) (hCQ n))
  convert hh using 1
  funext n ω
  rw [coordinate_energy _ _ (hlam n)]
  have hn : (dimension (Q n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd n)
  have hl := (hlam n).ne'
  field_simp

end GaussianEigenspaceSampling
end ResidualProcesses

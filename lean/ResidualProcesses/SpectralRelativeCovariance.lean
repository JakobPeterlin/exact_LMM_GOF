import ResidualProcesses.OrthogonalBlockBasis
import Mathlib.Analysis.Matrix.Order
import ResidualProcesses.LikelihoodPrediction

/-! Principal symmetric square roots and relative covariance errors in a
constructed commuting projector family. All norms below are Euclidean
operator norms, not entrywise matrix norms. -/

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false

namespace ResidualProcesses
namespace SpectralRelativeCovariance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def spectral (P : J → Matrix I I ℝ) (a : J → ℝ) : Matrix I I ℝ := ∑ j, a j • P j

/-- Covariance actions and completeness give the actual spectral sum. -/
theorem covariance_sum (P : J → Matrix I I ℝ) (hc : ∑ j, P j=1)
    (C : Matrix I I ℝ) (a : J → ℝ) (he : ∀ j, C*P j=a j • P j) : C=spectral P a := by
  calc
    C = C*(∑ j, P j) := by rw [hc,Matrix.mul_one]
    _ = spectral P a := by simp only [Matrix.mul_sum,he,spectral]

/-- Multiplication in the actual mutually orthogonal projector algebra. -/
theorem spectral_mul (P : J → Matrix I I ℝ) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (a b : J → ℝ) :
    spectral P a*spectral P b=spectral P (fun j ↦ a j*b j) := by
  rw [spectral,spectral,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.mul_sum]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.smul_mul,Matrix.mul_smul,hi,smul_smul]
  · intro k hk hkj
    rw [Matrix.smul_mul,Matrix.mul_smul,ho j k (Ne.symm hkj),smul_zero,smul_zero]
  · simp

theorem spectral_one (P : J → Matrix I I ℝ) (hc : ∑ j, P j=1) : spectral P (fun _ ↦ 1)=1 := by
  simpa only [spectral,one_smul] using hc

/-- Each actual symmetric idempotent is positive semidefinite. -/
theorem projector_nonnegative (Q : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q) : Q.PosSemidef := by
  have hh := Matrix.posSemidef_self_mul_conjTranspose Q
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hs,hi] using hh

theorem spectral_nonnegative (P : J → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) : (spectral P a).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun j _ ↦ (projector_nonnegative (P j) (hs j) (hi j)).smul (ha j))

/-- The principal square root, not an arbitrary factor, has the original
projector eigenvectors and the positive scalar square roots. -/
theorem principal_sqrt (P : J → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    CFC.sqrt (spectral P a)=spectral P (fun j ↦ Real.sqrt (a j)) := by
  apply CFC.sqrt_unique
  · rw [spectral_mul P hi ho]
    congr 1
    funext j
    exact Real.mul_self_sqrt (ha j)
  · exact (spectral_nonnegative P hs hi _ (fun j ↦ Real.sqrt_nonneg _)).nonneg

/-- The genuine inverse of that principal square root, valid at zero random
component variances whenever the full observation eigenvalues stay positive. -/
theorem inverse_principal_sqrt (P : J → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (hc : ∑ j, P j=1)
    (a : J → ℝ) (ha : ∀ j, 0 < a j) :
    (CFC.sqrt (spectral P a))⁻¹=spectral P (fun j ↦ (Real.sqrt (a j))⁻¹) := by
  rw [principal_sqrt P hs hi ho a (fun j ↦ (ha j).le)]
  apply Matrix.inv_eq_right_inv
  rw [spectral_mul P hi ho]
  have he : (fun j ↦ Real.sqrt (a j)*(Real.sqrt (a j))⁻¹)=fun _ : J ↦ (1 : ℝ) := by
    funext j
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (ha j)).ne'
  rw [he,spectral_one P hc]

/-- Exact whole-observation relative error expressed in the same original
projectors. This is stronger than entrywise variance-component consistency. -/
theorem relative_error (P : J → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (hc : ∑ j, P j=1)
    (a b : J → ℝ) (ha : ∀ j, 0 < a j) :
    (CFC.sqrt (spectral P a))⁻¹*(spectral P b-spectral P a)*(CFC.sqrt (spectral P a))⁻¹=
      spectral P (fun j ↦ b j/a j-1) := by
  have hsub : spectral P b-spectral P a=spectral P (fun j ↦ b j-a j) := by
    simp only [spectral,sub_smul,Finset.sum_sub_distrib]
  rw [inverse_principal_sqrt P hs hi ho hc a ha,hsub,spectral_mul P hi ho,spectral_mul P hi ho]
  congr 1
  funext j
  have hh := Real.sq_sqrt (ha j).le
  have hp := (Real.sqrt_pos.mpr (ha j)).ne'
  have hn := (ha j).ne'
  field_simp
  rw [hh]

/-- Symmetric idempotents contract in Euclidean operator norm, including
zero-dimensional blocks. -/
theorem projector_norm_le (Q : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q) : ‖Q‖ ≤ 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self Q
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,hs,hi] at hh
  nlinarith [norm_nonneg Q]

/-- A finite, dimension-free operator bound for the full relative covariance
error. It is suitable for stochastic convergence with a fixed number of blocks. -/
theorem relative_norm_bound (P : J → Matrix I I ℝ)
    (hs : ∀ j, (P j).transpose=P j) (hi : ∀ j, P j*P j=P j)
    (ho : ∀ j k, j≠k → P j*P k=0) (hc : ∑ j, P j=1)
    (a b : J → ℝ) (ha : ∀ j, 0 < a j) :
    ‖(CFC.sqrt (spectral P a))⁻¹*(spectral P b-spectral P a)*(CFC.sqrt (spectral P a))⁻¹‖ ≤
      ∑ j, |b j/a j-1| := by
  rw [relative_error P hs hi ho hc a b ha,spectral]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (projector_norm_le (P j) (hs j) (hi j))


/-- Relative consistency of the finitely many genuine eigenvalues controls
the whole original covariance in operator norm, without a dimension factor. -/
theorem relative_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → MeasureTheory.Measure Ω)
    (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (P : (n : ℕ) → J → Matrix (I n) (I n) ℝ)
    (hs : ∀ n j, (P n j).transpose=P n j) (hi : ∀ n j, P n j*P n j=P n j)
    (ho : ∀ n j k, j≠k → P n j*P n k=0) (hc : ∀ n, ∑ j, P n j=1)
    (a : ℕ → J → ℝ) (b : ℕ → Ω → J → ℝ) (ha : ∀ n j, 0 < a n j)
    (hlim : ∀ j, LikelihoodPrediction.Converges μ (fun n ω ↦ b n ω j/a n j) 1) :
    StochasticBounds.Small μ (fun n ω ↦
      ‖(CFC.sqrt (spectral (P n) (a n)))⁻¹*(spectral (P n) (b n ω)-spectral (P n) (a n))*
        (CFC.sqrt (spectral (P n) (a n)))⁻¹‖) := by
  have habs j : StochasticBounds.Small μ (fun n ω ↦ |b n ω j/a n j-1|) := by
    simpa only [StochasticBounds.Small,LikelihoodPrediction.Converges,Real.norm_eq_abs,abs_abs] using hlim j
  have hsum (s : Finset J) : StochasticBounds.Small μ (fun n ω ↦ ∑ j ∈ s, |b n ω j/a n j-1|) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using ShrinkingProbabilityBounds.deterministic_small μ (fun _ ↦ 0) tendsto_const_nhds
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using StochasticBounds.small_add μ _ _ (habs j) ih
  apply StochasticBounds.small_of_norm_le μ _ _ (hsum Finset.univ)
  intro n ω
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun j _ ↦ abs_nonneg _))]
  exact relative_norm_bound (P n) (hs n) (hi n) (ho n) (hc n) (a n) (b n ω) (ha n)

end SpectralRelativeCovariance
end ResidualProcesses

import ResidualProcesses.DiagnosticCovariance

/-! Proposition S-exact-F for an arbitrary whitener. Any square matrix A with
A V Aᵀ = 1, V the fitted relative covariance, that fixes the pure-error projection R
(A R = R) satisfies Aᵀ R = R; the fitted fixed-part secondary matrix J = A M V^{1/2}
fixes R on both sides; its Gram matrix is 1 − (A X)(XᵀV⁻¹X)⁻¹(A X)ᵀ, a symmetric
idempotent; and (J − R)(J − R)ᵀ = J Jᵀ − R is positive semidefinite, at most 1 and at most 1 − R.
The symmetric-root case is assembled with the conditional laws in
`ConditionalDiagnosticAssembly.general_conditional_representation`; this module is the
matrix part for every other whitener, such as the structured factor of the one-level
implementation, whose primary marks are covered by
`ExactConditionalCalibration.exact_conditional_calibration_general`. -/

open Matrix
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace GeneralWhitenerGram

open ProjectedLikelihood GeneralProjection ProjectionGeometry GLSProjections
  GLSCovariance LMMOracle DiagnosticDecomposition DiagnosticCovariance

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- The fitted fixed-part secondary matrix of a whitener A: A times the GLS residual map
times the symmetric root of the fitted covariance (the generating factor of the draws). -/
noncomputable def whitenedSecondary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A*residual X (relativeCovariance Z G)*CFC.sqrt (relativeCovariance Z G)

/-- The projector onto the whitened fixed design, (A X)(XᵀV⁻¹X)⁻¹(A X)ᵀ. -/
noncomputable def whitenedDesignProjector (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (A*X)*(information X (relativeCovariance Z G))⁻¹*(A*X).transpose

/-- A V Aᵀ = 1 makes AᵀA the inverse of V. -/
theorem whitener_transpose_mul (Z : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (A : Matrix ι ι ℝ)
    (hAV : A*relativeCovariance Z G*A.transpose = 1) :
    A.transpose*A = (relativeCovariance Z G)⁻¹ := by
  have h1 : A.transpose*(A*relativeCovariance Z G) = 1 := mul_eq_one_comm.mp hAV
  exact (Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact h1)).symm

/-- A whitener that fixes R is fixed by R from the other side: AᵀR = V⁻¹R = R. -/
theorem whitener_transpose_fixes (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (hG : G.PosSemidef) (A : Matrix ι ι ℝ)
    (hAV : A*relativeCovariance Z G*A.transpose = 1)
    (hAR : A*noiseProjection Z X = noiseProjection Z X) :
    A.transpose*noiseProjection Z X = noiseProjection Z X := by
  calc
    A.transpose*noiseProjection Z X = A.transpose*(A*noiseProjection Z X) := by rw [hAR]
    _ = (relativeCovariance Z G)⁻¹*noiseProjection Z X := by
      rw [← Matrix.mul_assoc,whitener_transpose_mul Z G A hAV]
    _ = noiseProjection Z X := inverse_fixes_combined Z X G hG

/-- The secondary matrix of a general whitener fixes the pure-error projection on both
sides, its Gram matrix is one minus the whitened-design projector, that projector is a
symmetric idempotent, and the extra term's covariance is Σ − R, a positive contraction bounded by 1 − R. -/
theorem general_whitener_secondary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (hG : G.PosSemidef) (hX : Function.Injective X.mulVec) (A : Matrix ι ι ℝ)
    (hAV : A*relativeCovariance Z G*A.transpose = 1)
    (hAR : A*noiseProjection Z X = noiseProjection Z X) :
    whitenedSecondary Z X G A*noiseProjection Z X = noiseProjection Z X ∧
    noiseProjection Z X*whitenedSecondary Z X G A = noiseProjection Z X ∧
    whitenedSecondary Z X G A*(whitenedSecondary Z X G A).transpose =
      1-whitenedDesignProjector Z X G A ∧
    (whitenedDesignProjector Z X G A).transpose = whitenedDesignProjector Z X G A ∧
    whitenedDesignProjector Z X G A*whitenedDesignProjector Z X G A =
      whitenedDesignProjector Z X G A ∧
    (whitenedSecondary Z X G A-noiseProjection Z X)*
      (whitenedSecondary Z X G A-noiseProjection Z X).transpose =
      whitenedSecondary Z X G A*(whitenedSecondary Z X G A).transpose-noiseProjection Z X ∧
    (whitenedSecondary Z X G A*(whitenedSecondary Z X G A).transpose-
      noiseProjection Z X).PosSemidef ∧
    whitenedSecondary Z X G A*(whitenedSecondary Z X G A).transpose-noiseProjection Z X ≤ 1 ∧
    whitenedSecondary Z X G A*(whitenedSecondary Z X G A).transpose-noiseProjection Z X ≤
      1-noiseProjection Z X := by
  have hV : (relativeCovariance Z G).PosDef := relative_covariance_posDef Z G hG
  have hRt : (noiseProjection Z X).transpose = noiseProjection Z X :=
    residual_matrix_symmetric (Matrix.fromCols Z X)
  have hsqR : CFC.sqrt (relativeCovariance Z G)*noiseProjection Z X = noiseProjection Z X :=
    sqrt_fixes_combined Z X G hG
  have hMR : residual X (relativeCovariance Z G)*noiseProjection Z X = noiseProjection Z X :=
    residual_fixes_combined Z X G hG
  have hJR : whitenedSecondary Z X G A*noiseProjection Z X = noiseProjection Z X := by
    rw [whitenedSecondary,Matrix.mul_assoc,hsqR,Matrix.mul_assoc,hMR,hAR]
  have hRA : noiseProjection Z X*A = noiseProjection Z X := by
    have h := congrArg Matrix.transpose (whitener_transpose_fixes Z X G hG A hAV hAR)
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,hRt] using h
  have hRM : noiseProjection Z X*residual X (relativeCovariance Z G) = noiseProjection Z X := by
    rw [GLSProjections.residual,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      show noiseProjection Z X*X = 0 from (augmented_annihilates Z X).2,Matrix.zero_mul,sub_zero]
  have hsqt : (CFC.sqrt (relativeCovariance Z G)).transpose = CFC.sqrt (relativeCovariance Z G) := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (relativeCovariance Z G)).star_eq
  have hRsq : noiseProjection Z X*CFC.sqrt (relativeCovariance Z G) = noiseProjection Z X := by
    have h := congrArg Matrix.transpose hsqR
    simpa only [Matrix.transpose_mul,hRt,hsqt] using h
  have hRJ : noiseProjection Z X*whitenedSecondary Z X G A = noiseProjection Z X := by
    rw [whitenedSecondary,← Matrix.mul_assoc,← Matrix.mul_assoc,hRA,hRM,hRsq]
  have hgram : whitenedSecondary Z X G A*(whitenedSecondary Z X G A).transpose =
      1-whitenedDesignProjector Z X G A := by
    rw [whitenedSecondary,secondary_gram (A*residual X (relativeCovariance Z G))
      (relativeCovariance Z G) hV.posSemidef,
      transformed_covariance_formula X (relativeCovariance Z G) A hX hV,hAV,
      whitenedDesignProjector]
  have hIt : (information X (relativeCovariance Z G)).transpose =
      information X (relativeCovariance Z G) := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (information_posDef X _ hX hV).isHermitian
  have hPt : (whitenedDesignProjector Z X G A).transpose = whitenedDesignProjector Z X G A := by
    unfold whitenedDesignProjector
    generalize A*X = B
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv,hIt,Matrix.mul_assoc]
  have hXAAX : (A*X).transpose*(A*X) = information X (relativeCovariance Z G) := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.transpose,
      whitener_transpose_mul Z G A hAV,information,Matrix.mul_assoc]
  have hPP : whitenedDesignProjector Z X G A*whitenedDesignProjector Z X G A =
      whitenedDesignProjector Z X G A := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (information_posDef X _ hX hV).isUnit
    rw [whitenedDesignProjector]
    calc
      _ = (A*X)*((information X (relativeCovariance Z G))⁻¹*((A*X).transpose*(A*X))*
            (information X (relativeCovariance Z G))⁻¹)*(A*X).transpose := by
        simp only [Matrix.mul_assoc]
      _ = (A*X)*((information X (relativeCovariance Z G))⁻¹*information X (relativeCovariance Z G)*
            (information X (relativeCovariance Z G))⁻¹)*(A*X).transpose := by
        rw [hXAAX]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
  have hP : (whitenedDesignProjector Z X G A).PosSemidef := by
    have h := (information_posDef X _ hX hV).inv.posSemidef.mul_mul_conjTranspose_same (A*X)
    simpa only [whitenedDesignProjector,Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hJJ : whitenedSecondary Z X G A*(whitenedSecondary Z X G A).transpose ≤ 1 := by
    rw [hgram]
    exact sub_le_self 1 hP.nonneg
  obtain ⟨he,hp,hl⟩ := extra_covariance Z X (whitenedSecondary Z X G A) hJR hJJ
  exact ⟨hJR,hRJ,hgram,hPt,hPP,he,hp,hl,sub_le_sub_right hJJ _⟩

end GeneralWhitenerGram
end ResidualProcesses

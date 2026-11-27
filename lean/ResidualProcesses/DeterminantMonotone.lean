import ResidualProcesses.LowRankDeterminant
import ResidualProcesses.GaussianMatrixLaws

/-! Loewner monotonicity of the determinant on positive definite matrices,
and the compression inequality for `log det(I + A)` used by the REML part of
the working-covariance noise lemma (`lem:working-noise`). -/

open Matrix
open scoped MatrixOrder

namespace ResidualProcesses
namespace DeterminantMonotone

variable {ι r : Type*} [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r]

/-- A positive semidefinite contraction has determinant at most one. -/
theorem det_le_one_of_le_one (T : Matrix ι ι ℝ) (hT : T.PosSemidef)
    (hT1 : (1-T).PosSemidef) : T.det ≤ 1 := by
  rw [hT.isHermitian.det_eq_prod_eigenvalues]
  have hle : ∀ i, hT.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    have he := hT.isHermitian.eigenvalues_eq i
    set v := ⇑(hT.isHermitian.eigenvectorBasis i) with hv
    have hq := hT1.dotProduct_mulVec_nonneg v
    have hnorm : star v ⬝ᵥ v=1 := by
      have h1 := (hT.isHermitian.eigenvectorBasis.orthonormal.1 i)
      have h2 : (star v ⬝ᵥ v)=‖hT.isHermitian.eigenvectorBasis i‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [hv,star_trivial,dotProduct,pow_two]
      rw [h2,h1,one_pow]
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,hnorm] at hq
    simp only [RCLike.re_to_real] at he
    linarith
  exact Finset.prod_le_one₀ (fun i _ ↦ hT.eigenvalues_nonneg i) (fun i _ ↦ hle i)

/-- Loewner monotonicity of the determinant: `0 ≺ M ⪯ N ⇒ det M ≤ det N`. -/
theorem det_le_det (M N : Matrix ι ι ℝ) (hM : M.PosSemidef) (hN : N.PosDef)
    (hMN : (N-M).PosSemidef) : M.det ≤ N.det := by
  set s := CFC.sqrt N with hs
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg N
  have hss : s*s=N := CFC.sqrt_mul_sqrt_self N hN.posSemidef.nonneg
  have hsU : IsUnit s := (CFC.isUnit_sqrt_iff _ hN.posSemidef.nonneg).2 hN.isUnit
  have hsdet : IsUnit s.det := (Matrix.isUnit_iff_isUnit_det s).mp hsU
  have hsym : s.transpose=s := by
    have hh := hs0.posSemidef.isHermitian
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  set R := s⁻¹ with hR
  have hRsym : R.transpose=R := by rw [hR,Matrix.transpose_nonsing_inv,hsym]
  have hRs : R*s=1 := Matrix.nonsing_inv_mul s hsdet
  have hsR : s*R=1 := Matrix.mul_nonsing_inv s hsdet
  have hRNR : R*N*R=1 := by
    rw [← hss,← Matrix.mul_assoc,hRs,Matrix.one_mul,hsR]
  set T := R*M*R with hT
  have hTpsd : T.PosSemidef := by
    have hh := hM.mul_mul_conjTranspose_same R
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hRsym,hT] using hh
  have h1T : (1-T).PosSemidef := by
    have hh := hMN.mul_mul_conjTranspose_same R
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,hRsym,Matrix.mul_sub,
      Matrix.sub_mul,hRNR] at hh
    simpa only [hT,Matrix.mul_assoc] using hh
  have hdetT := det_le_one_of_le_one T hTpsd h1T
  have hTdet : T.det=M.det*(R.det*R.det) := by
    rw [hT,Matrix.det_mul,Matrix.det_mul]
    ring
  have hRR : R.det*R.det*N.det=1 := by
    have hh := congrArg Matrix.det hRNR
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at hh
    linarith
  have hNpos := hN.det_pos
  have hRRpos : 0 < R.det*R.det := by
    by_contra hcon
    have h0 : R.det*R.det ≤ 0 := le_of_not_gt hcon
    have : R.det*R.det*N.det ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hNpos.le
    linarith
  have hfinal : M.det*(R.det*R.det) ≤ 1 := hTdet ▸ hdetT
  calc
    M.det=M.det*(R.det*R.det*N.det) := by rw [hRR,mul_one]
    _ = (M.det*(R.det*R.det))*N.det := by ring
    _ ≤ 1*N.det := mul_le_mul_of_nonneg_right hfinal hNpos.le
    _ = N.det := one_mul _

/-- Compression by orthonormal columns cannot increase `det(I + A)`. -/
theorem det_one_add_compression (E : Matrix ι r ℝ) (hE : E.transpose*E=1)
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    (1+E.transpose*A*E).det ≤ (1+A).det := by
  set s := CFC.sqrt A with hs
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg A
  have hss : s*s=A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hsym : s.transpose=s := by
    have hh := hs0.posSemidef.isHermitian
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  -- Sylvester: det(1 + (Eᵀ s)(s E)) = det(1 + (s E)(Eᵀ s)).
  have hsyl : (1+E.transpose*A*E).det=(1+s*(E*E.transpose)*s).det := by
    have h := Matrix.det_one_add_mul_comm (E.transpose*s) (s*E)
    have h1 : E.transpose*s*(s*E)=E.transpose*A*E := by
      rw [← hss]; simp only [Matrix.mul_assoc]
    have h2 : s*E*(E.transpose*s)=s*(E*E.transpose)*s := by
      simp only [Matrix.mul_assoc]
    rw [h1,h2] at h
    exact h
  rw [hsyl]
  apply det_le_det
  · have hK : (s*(E*E.transpose)*s).PosSemidef := by
      have hh := (Matrix.posSemidef_self_mul_conjTranspose (s*E))
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,hsym,
        Matrix.mul_assoc] using hh
    exact Matrix.PosSemidef.one.add hK
  · exact Matrix.PosDef.one.add_posSemidef hA
  · -- (1 + A) - (1 + s E Eᵀ s) = s (1 - E Eᵀ) s ⪰ 0, since E Eᵀ is a projection.
    have hP : (1-E*E.transpose).PosSemidef := by
      have hidem : (1-E*E.transpose)*(1-E*E.transpose)=1-E*E.transpose := by
        have hEE : E*E.transpose*(E*E.transpose)=E*E.transpose := by
          rw [Matrix.mul_assoc,← Matrix.mul_assoc E.transpose,hE,Matrix.one_mul]
        rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
          Matrix.one_mul,hEE]
        abel
      have hsymP : (1-E*E.transpose).transpose=1-E*E.transpose := by
        rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,Matrix.transpose_transpose]
      have hh := Matrix.posSemidef_self_mul_conjTranspose (1-E*E.transpose)
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hsymP,hidem] using hh
    have hh := hP.mul_mul_conjTranspose_same s
    have he : (1+A)-(1+s*(E*E.transpose)*s)=s*(1-E*E.transpose)*s.transpose := by
      rw [hsym,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hss]
      abel
    rw [he]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh

/-- The logarithmic form used for REML. -/
theorem logdet_compression (E : Matrix ι r ℝ) (hE : E.transpose*E=1)
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (t : ℝ) (ht : 0 < t) :
    Real.log (1+t⁻¹ • (E.transpose*A*E)).det ≤ Real.log (1+t⁻¹ • A).det := by
  have hA' : (t⁻¹ • A).PosSemidef := hA.smul (inv_nonneg.mpr ht.le)
  have hc : (1+t⁻¹ • (E.transpose*A*E))=1+E.transpose*(t⁻¹ • A)*E := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
  have hpos : 0 < (1+E.transpose*(t⁻¹ • A)*E).det := by
    have hK : (E.transpose*(t⁻¹ • A)*E).PosSemidef := by
      have hh := hA'.conjTranspose_mul_mul_same E
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh
    exact (Matrix.PosDef.one.add_posSemidef hK).det_pos
  rw [hc]
  exact Real.log_le_log hpos (det_one_add_compression E hE (t⁻¹ • A) hA')

end DeterminantMonotone
end ResidualProcesses

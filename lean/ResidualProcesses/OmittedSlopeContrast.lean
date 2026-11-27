import ResidualProcesses.OmittedSlopeSampling

/-! The actual quadratic profile contrast in (OS) lies in pure observation
error. Its Gaussian numerator law is derived from the original sampling
covariance, rather than supplied as an oracle-law hypothesis. -/
open Matrix Finset MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeContrast
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry ProjectorFixedSplit
open GaussianMatrixTransforms PredictionMatrices
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def quadratic (m : L → ℕ) (s : ℕ) : Matrix (Obs m (3*s)) Unit ℝ :=
  within m (3*s) (fun j ↦ 3*(profile s j)^2-2)

/-- Each actual group-slope column is orthogonal to the quadratic contrast. -/
theorem slope_orthogonal (m : L → ℕ) (s : ℕ) (l : L) :
    (groupSlope m (3*s) (profile s) l).transpose*quadratic m s=0 := by
  ext a u
  change (∑ i : Obs m (3*s), (if i.1 l=a then profile s i.2 else 0)*
    (3*(profile s i.2)^2-2))=0
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro c hc
  by_cases h : c l=a
  · simp only [h,ite_true,profile_quadratic_orthogonal]
  · simp [h]

/-- The native omitted-slope projection removes none of the quadratic contrast. -/
theorem slope_projection_zero (m : L → ℕ) (hm : ∀ r, 0 < m r)
    (s : ℕ) (hs : 0 < s) (l : L) :
    fixedProjection (groupSlope m (3*s) (profile s) l)*quadratic m s=0 := by
  rw [slope_projection m hm (3*s) (profile s) (repeated_energy_positive s hs) l,
    Matrix.smul_mul,Matrix.mul_assoc,slope_orthogonal,Matrix.mul_zero,smul_zero]

/-- The actual pure-error projector fixes the quadratic contrast. -/
theorem H_fixes (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L) :
    H m (3*s) (profile s) l*quadratic m s=quadratic m s := by
  have hc := (BalancedCrossedFixedSpectrum.within_space m hm (3*s) (by omega) l
    (quadratic m s) (fun r ↦ intercept_within m (3*s) _ (sum_quadratic s) r)).2
  rw [H,Matrix.sub_mul,hc,slope_projection_zero m hm s hs l,sub_zero]

/-- The contrast carries no omitted-slope direction at all. -/
theorem E_annihilates (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L) :
    E m (3*s) (profile s) l*quadratic m s=0 := by
  calc
    _ = E m (3*s) (profile s) l*(H m (3*s) (profile s) l*quadratic m s) := by
      rw [H_fixes m hm s hs l]
    _ = 0 := by rw [← Matrix.mul_assoc,orthogonal m hm (3*s) (by omega) _ (sum_profile s) l,Matrix.zero_mul]

/-- Its true covariance eigenvalue is exactly the observation-error variance,
regardless of the magnitude of any intercept or omitted-slope component. -/
theorem covariance_action (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) :
    trueCovariance m (3*s) (profile s) l t u tau*quadratic m s=t • quadratic m s := by
  calc
    _ = trueCovariance m (3*s) (profile s) l t u tau*
        (H m (3*s) (profile s) l*quadratic m s) := by rw [H_fixes m hm s hs l]
    _ = _ := by
      rw [← Matrix.mul_assoc,(covariance_actions m hm (3*s) (by omega) _
        (sum_profile s) (repeated_energy_positive s hs) l t u tau).2,
        Matrix.smul_mul,H_fixes m hm s hs l]

/-- Exact normalization: the squared contrast norm is twice the original n. -/
theorem energy (m : L → ℕ) (s : ℕ) :
    (quadratic m s).transpose*quadratic m s=
      (2*(Fintype.card (Obs m (3*s)) : ℝ)) • 1 := by
  rw [quadratic,within_gram,quadratic_energy]
  congr 1
  simp only [Obs,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- The contrast annihilates the original fixed mean, including a zero slope. -/
theorem mean_zero (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L) :
    (quadratic m s).transpose*BalancedFixedSpace.design (within m (3*s) (profile s))=0 := by
  have hH := (H_projector m hm (3*s) (by omega) _ (sum_profile s) l).1
  have hq := congrArg Matrix.transpose (H_fixes m hm s hs l)
  rw [Matrix.transpose_mul,hH] at hq
  calc
    _ = ((quadratic m s).transpose*H m (3*s) (profile s) l)*
        BalancedFixedSpace.design (within m (3*s) (profile s)) := by rw [hq]
    _ = 0 := by
      rw [Matrix.mul_assoc,(mean_annihilated m hm (3*s) (by omega) _ (sum_profile s) l).2,Matrix.mul_zero]

/-- The unnormalised scalar numerator has the stated exact Gaussian law
on the original sample space; all random-effect terms disappear. -/
theorem numerator_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ)
    (ε : Ω → Obs m (3*s) → ℝ) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m (3*s) (profile s) l t u tau)
    (beta : Unit ⊕ Unit → ℝ) :
    HasLaw (fun ω ↦ ((quadratic m s).transpose *ᵥ
      (BalancedFixedSpace.design (within m (3*s) (profile s)) *ᵥ beta+ε ω)) ())
      (gaussianReal 0 (2*(Fintype.card (Obs m (3*s)) : ℝ)*t).toNNReal) P := by
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,mean_zero m hm s hs l,Matrix.zero_mulVec,zero_add]
  let A := (quadratic m s).transpose
  have hg := (matrix_gaussian ε hε A).eval ()
  have hc := matrix_cross_covariance ε (fun i ↦ (hε.eval i).memLp_two) A A () ()
  have ha : A*covarianceMatrix ε P*A.transpose=
      (2*(Fintype.card (Obs m (3*s)) : ℝ)*t) • (1 : Matrix Unit Unit ℝ) := by
    dsimp [A]
    rw [Matrix.transpose_transpose,Matrix.mul_assoc,hcov,covariance_action m hm s hs l t u tau,
      Matrix.mul_smul,energy,smul_smul]
    congr 1
    ring
  have hmA := matrix_centered ε (fun i ↦ (hε.eval i).integrable) hmean A ()
  have hv : Var[fun ω ↦ (A *ᵥ ε ω) ();P]=2*(Fintype.card (Obs m (3*s)) : ℝ)*t := by
    rw [ha] at hc
    simpa only [covariance_self hg.aemeasurable,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using hc
  refine ⟨hg.aemeasurable,?_⟩
  rw [hg.map_eq_gaussianReal,hmA,hv]
/-- Dividing by the native sqrt(2n) gives exactly N(0,t), even under
the omitted slope and arbitrary nonnegative intercept components. -/
theorem normalized_numerator_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 ≤ t) (u : L → ℝ) (tau : ℝ)
    (ε : Ω → Obs m (3*s) → ℝ) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m (3*s) (profile s) l t u tau)
    (beta : Unit ⊕ Unit → ℝ) :
    HasLaw (fun ω ↦ ((quadratic m s).transpose *ᵥ
      (BalancedFixedSpace.design (within m (3*s) (profile s)) *ᵥ beta+ε ω)) ()/
        Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))
      (gaussianReal 0 t.toNNReal) P := by
  letI : Nonempty (Obs m (3*s)) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,by omega⟩)⟩
  have hN : (0 : ℝ)<2*(Fintype.card (Obs m (3*s)) : ℝ) := by
    exact mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hl := gaussianReal_div_const (numerator_law P m hm s hs l t u tau ε hε hmean hcov beta)
    (Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))
  have hv : (2*(Fintype.card (Obs m (3*s)) : ℝ)*t).toNNReal/
      (NNReal.mk ((Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))^2) (sq_nonneg _))=t.toNNReal := by
    apply NNReal.coe_injective
    change ((2*(Fintype.card (Obs m (3*s)) : ℝ)*t).toNNReal : ℝ)/
      (Real.sqrt (2*(Fintype.card (Obs m (3*s)) : ℝ)))^2=(t.toNNReal : ℝ)
    simp only [Real.toNNReal_of_nonneg ht,
      Real.toNNReal_of_nonneg (mul_nonneg hN.le ht),NNReal.coe_mk,Real.sq_sqrt hN.le]
    exact mul_div_cancel_left₀ t hN.ne'
  simpa only [zero_div,hv] using hl

end OmittedSlopeContrast
end ResidualProcesses

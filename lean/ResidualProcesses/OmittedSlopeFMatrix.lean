import ResidualProcesses.OmittedSlopeContrast
import ResidualProcesses.OmittedSlopeGLS
import ResidualProcesses.PositiveRootActions

/-! Exact original-design F grid reduction for the repeated profile model.
The covariance is the actual feasible working crossed-intercept covariance. -/
open Matrix Finset
open scoped MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ResidualProcesses
namespace OmittedSlopeFMatrix
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeContrast
open BalancedCrossedLikelihood
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def primary (m : L → ℕ) (s : ℕ) (t : ℝ) (lam : L → ℝ) :=
  (CFC.sqrt (covariance m (3*s) t lam))⁻¹*
    GLSProjections.residual (BalancedFixedSpace.design (within m (3*s) (profile s)))
      (covariance m (3*s) t lam)

/-- Positivity follows from the native feasible variance parameters. -/
theorem working_positive (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) :
    (covariance m (3*s) t lam).PosDef := by
  obtain ⟨hQ,hi,ho,hc⟩ := BalancedCrossedFixedSpectrum.block_properties m hm (3*s) (by omega) l
    (within m (3*s) (profile s)) (fun r ↦ intercept_within m (3*s) _ (sum_profile s) r)
  exact PartitionedSpectralLikelihood.covariance_positive _ hQ hi ho hc _ _
    (blockValues_positive t lam ht hlam)
    (covariance_actions m hm (3*s) (by omega) l _
      (fun r ↦ intercept_within m (3*s) _ (sum_profile s) r) t lam)

/-- The actual principal-root mark matrix is symmetric and kills both
original fixed columns on the left. -/
theorem primary_properties (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) :
    (primary m s t lam).transpose=primary m s t lam ∧
      (BalancedFixedSpace.design (within m (3*s) (profile s))).transpose*primary m s t lam=0 :=
  PositiveRootActions.symmetric_diagnostic _
    (OmittedSlopeGeometry.design_injective m hm (3*s) (by omega) _ (sum_profile s)
      (OmittedSlopeGeometry.repeated_energy_positive s hs) l) _
    (working_positive m hm s hs l t ht lam hlam)
    (OmittedSlopeGLS.repeated_estimator_eq_ols m hm s hs l t ht lam hlam)

/-- The original quadratic contrast has eigenvalue t for every working fit. -/
theorem working_action (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (lam : L → ℝ) :
    covariance m (3*s) t lam*quadratic m s=t • quadratic m s := by
  have hh := OmittedSlopeContrast.covariance_action m hm s hs l t
    (variances m (3*s) t lam) 0
  simpa only [OmittedSlopeGeometry.trueCovariance,zero_smul,add_zero,covariance] using hh

/-- Exact native contrast row of the actual F primary matrix. -/
theorem primary_contrast (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) :
    (quadratic m s).transpose*primary m s t lam=(Real.sqrt t)⁻¹ • (quadratic m s).transpose := by
  let D := BalancedFixedSpace.design (within m (3*s) (profile s))
  have hD := OmittedSlopeGeometry.design_injective m hm (3*s) (by omega) _ (sum_profile s)
    (OmittedSlopeGeometry.repeated_energy_positive s hs) l
  have hR : GLSProjections.residual D (covariance m (3*s) t lam)=GeneralProjection.residualMatrix D := by
    rw [GLSProjections.residual,OmittedSlopeGLS.repeated_estimator_eq_ols m hm s hs l t ht lam hlam,
      InvariantGLS.ols_projection D hD,ProjectorFixedSplit.fixedProjection]
    abel
  have hq := ProjectionGeometry.annihilator_fixes_residual D (quadratic m s).transpose
    (mean_zero m hm s hs l)
  have hqt := congrArg Matrix.transpose hq
  simp only [Matrix.transpose_mul,GeneralProjection.residual_matrix_symmetric,Matrix.transpose_transpose] at hqt
  have ha : primary m s t lam*quadratic m s=(Real.sqrt t)⁻¹ • quadratic m s := by
    rw [primary,Matrix.mul_assoc,hR,hqt]
    exact PositiveRootActions.inverse_sqrt_action _ (working_positive m hm s hs l t ht lam hlam)
      _ t ht (working_action m hm s hs l t lam)
  simpa only [Matrix.transpose_mul,(primary_properties m hm s hs l t ht lam hlam).1,
    Matrix.transpose_smul] using congrArg Matrix.transpose ha

noncomputable def coefficient (f : ℝ → ℝ) : ℝ := (f (-1)-2*f 0+f 1)/6
noncomputable def fixedCoefficients (f : ℝ → ℝ) : Matrix (Unit ⊕ Unit) Unit ℝ :=
  fun j _ ↦ Sum.elim (fun _ ↦ (f (-1)+f 0+f 1)/3) (fun _ ↦ (f 1-f (-1))/2) j
noncomputable def weights (m : L → ℕ) (s : ℕ) (f : ℝ → ℝ) : Matrix (Obs m (3*s)) Unit ℝ :=
  fun i _ ↦ f (profile s i.2)

/-- Any function of the three actual profiles is an exact constant, linear
and quadratic combination, including arbitrary fitted thresholds/scales. -/
theorem profile_decomposition (f : ℝ → ℝ) (j : Fin 3) :
    f (ThreeProfileDesign.profile j)=
      (f (-1)+f 0+f 1)/3+(f 1-f (-1))/2*ThreeProfileDesign.profile j+
        coefficient f*(3*(ThreeProfileDesign.profile j)^2-2) := by
  fin_cases j <;> norm_num [ThreeProfileDesign.profile,coefficient] <;> ring

theorem weight_decomposition (m : L → ℕ) (s : ℕ) (f : ℝ → ℝ) :
    weights m s f=BalancedFixedSpace.design (within m (3*s) (profile s))*fixedCoefficients f+
      coefficient f • quadratic m s := by
  ext i u
  simp only [weights,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fintype.sum_sum_type,
    Fintype.sum_unique,BalancedFixedSpace.design,Matrix.fromCols,Sum.elim_inl,Sum.elim_inr,
    BalancedFixedSpace.intercept,within,fixedCoefficients,quadratic,one_mul,smul_eq_mul]
  change f (profile s i.2)=1*((f (-1)+f 0+f 1)/3)+
    profile s i.2*((f 1-f (-1))/2)+coefficient f*(3*(profile s i.2)^2-2)
  rw [one_mul]
  simpa only [mul_comm,profile] using profile_decomposition f
    (((finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm i.2).1)

/-- Every original F grid value is a common scalar numerator times a
profile coefficient. This holds for every feasible, data-dependent fit. -/
theorem primary_weight_row (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) (f : ℝ → ℝ) :
    (weights m s f).transpose*primary m s t lam=
      (coefficient f*(Real.sqrt t)⁻¹) • (quadratic m s).transpose := by
  rw [weight_decomposition,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_smul,
    Matrix.add_mul,Matrix.mul_assoc,(primary_properties m hm s hs l t ht lam hlam).2,
    Matrix.mul_zero,zero_add,Matrix.smul_mul,primary_contrast m hm s hs l t ht lam hlam,smul_smul]

/-- The actual fresh Gaussian reference has the identical profile multiplier
without the fitted-noise denominator. -/
theorem reference_weight_row (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) (f : ℝ → ℝ) :
    (weights m s f).transpose*(primary m s t lam*CFC.sqrt (covariance m (3*s) t lam))=
      coefficient f • (quadratic m s).transpose := by
  have hr := PositiveRootActions.sqrt_action _ (working_positive m hm s hs l t ht lam hlam).posSemidef
    (quadratic m s) t ht (working_action m hm s hs l t lam)
  have htq := congrArg Matrix.transpose hr
  have hsq : (CFC.sqrt (covariance m (3*s) t lam)).transpose=CFC.sqrt (covariance m (3*s) t lam) := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (covariance m (3*s) t lam)).star_eq
  simp only [Matrix.transpose_mul,Matrix.transpose_smul,hsq] at htq
  rw [← Matrix.mul_assoc,primary_weight_row m hm s hs l t ht lam hlam f,
    Matrix.smul_mul,htq,smul_smul,mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne',mul_one]
end OmittedSlopeFMatrix
end ResidualProcesses

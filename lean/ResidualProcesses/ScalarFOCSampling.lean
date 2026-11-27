import ResidualProcesses.ScalarFOCGeometry
import ResidualProcesses.OmittedSlopeCoefficientMoments
import ResidualProcesses.OmittedSlopeContrast
import ResidualProcesses.ScalarFRankLaw

/-! Sampling laws in model (OC) from the original centred Gaussian error
vector with the (OC) covariance: product-Gaussian laws of the row, column-
contrast and pure-error energies, the exact law (VN) of the normalized
quadratic contrast, N(0, sigma^2 + m tau^2), and a nondegenerate Gaussian
fitted slope (nonzero almost surely, also when beta = 0). -/
open Matrix MeasureTheory ProbabilityTheory Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFOCSampling
open BalancedCrossedCounts RepeatedProfileDesign ProjectorFixedSplit BalancedIncidenceProjection
open BalancedCrossedFixedSpectrum ScalarFOCGeometry GaussianEigenspaceSampling GaussianMatrixTransforms
open OrthogonalBlockBasis PredictionMatrices RandomLMMKernels OmittedSlopeContrast RepeatedProfileOLS
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A generic covariance eigen-block: standardized product-Gaussian law
and the energy identity, with an annihilated fixed mean. -/
theorem block_law {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → I → ℝ) (hme : Measurable e) (he : HasGaussianLaw e P)
    (hmean : ∀ i, (∫ ω, e ω i ∂P)=0)
    (Q : Matrix I I ℝ) (hQs : Q.transpose=Q) (hQi : Q*Q=Q) (lam : ℝ) (hlam : 0 < lam)
    (hact : covarianceMatrix e P*Q=lam • Q)
    (D : Matrix I F ℝ) (hQD : Q*D=0) (β : F → ℝ) :
    IdentDistrib (fun ω ↦ standardized Q lam *ᵥ e ω) id P (standardNormalLaw (Fin (dimension Q))) ∧
    ∀ ω, sqNorm (Q *ᵥ (D *ᵥ β+e ω))=lam*sqNorm (standardized Q lam *ᵥ e ω) := by
  refine ⟨standardized_law P e hme he hmean Q hQs hQi lam hlam hact,?_⟩
  intro ω
  rw [OmittedSlopeSampling.projection_energy Q hQs hQi,mean_removed Q hQs hQi D hQD β]
  exact coordinate_energy Q lam hlam (e ω)

variable (m s : ℕ) (hm : 0 < m) (hs : 0 < s)

/-- The actual row-factor energy of the one-level fit is the projected energy. -/
theorem factor_energy (y : OObs m s → ℝ) :
    BalancedCrossedLikelihood.factorEnergy (rows m) (3*s) (slopeColumn m s) y ()=
      sqNorm ((basis (rowBlock m s)).transpose *ᵥ y) := rfl

include hm hs in
/-- The actual error energy splits into column-contrast and pure-error energy. -/
theorem error_energy (y : OObs m s → ℝ) :
    BalancedCrossedLikelihood.errorEnergy (rows m) (3*s) (slopeColumn m s) y=
      sqNorm (E m s *ᵥ y)+sqNorm (H m s *ᵥ y) := by
  have hT := errorBlock_props m s hm hs
  have hE := E_projector m s
  have hH := H_projector m s hm hs
  change sqNorm ((basis (errorBlock m s)).transpose *ᵥ y)=_
  rw [← OmittedSlopeSampling.projection_energy _ hT.1 hT.2,errorBlock_split m s,Matrix.add_mulVec]
  have hz : (E m s *ᵥ y) ⬝ᵥ (H m s *ᵥ y)=0 := by
    rw [← dotProduct_transpose_mulVec,hH.1,Matrix.mulVec_mulVec,H_E m s hm hs,Matrix.zero_mulVec,
      dotProduct_zero]
  rw [sqNorm_eq_dot,dotProduct_add,add_dotProduct,add_dotProduct,hz,
    dotProduct_comm (H m s *ᵥ y) (E m s *ᵥ y),hz,add_zero,zero_add,← sqNorm_eq_dot,← sqNorm_eq_dot]

include hm in
theorem groupSize_rows : groupSize (rows m) (3*s) ()=3*(s : ℝ) := by
  have hm' : (m : ℝ)≠0 := by exact_mod_cast hm.ne'
  simp only [groupSize,card_obs]
  push_cast
  field_simp

include hm hs in
/-- Joint sampling statement for the three blocks under (OC). -/
theorem sampling (P : Measure Ω) [IsProbabilityMeasure P]
    (t u tau : ℝ) (ht : 0 < t) (hu : 0 ≤ u) (htau : 0 ≤ tau)
    (e : Ω → OObs m s → ℝ) (hme : Measurable e) (he : HasGaussianLaw e P)
    (hmean : ∀ i, (∫ ω, e ω i ∂P)=0)
    (hcov : covarianceMatrix e P=ocCovariance m s t u tau) (β : Unit ⊕ Unit → ℝ) :
    let y := fun ω ↦ design m s *ᵥ β+e ω
    let lU := t+3*(s : ℝ)*u
    let lE := t+tau*m
    IdentDistrib (fun ω ↦ standardized (rowBlock m s) lU *ᵥ e ω) id P
        (standardNormalLaw (Fin (dimension (rowBlock m s)))) ∧
      IdentDistrib (fun ω ↦ standardized (E m s) lE *ᵥ e ω) id P
        (standardNormalLaw (Fin (dimension (E m s)))) ∧
      IdentDistrib (fun ω ↦ standardized (H m s) t *ᵥ e ω) id P
        (standardNormalLaw (Fin (dimension (H m s)))) ∧
      (∀ ω, BalancedCrossedLikelihood.factorEnergy (rows m) (3*s) (slopeColumn m s) (y ω) ()=
        lU*sqNorm (standardized (rowBlock m s) lU *ᵥ e ω)) ∧
      (∀ ω, BalancedCrossedLikelihood.errorEnergy (rows m) (3*s) (slopeColumn m s) (y ω)=
        lE*sqNorm (standardized (E m s) lE *ᵥ e ω)+t*sqNorm (standardized (H m s) t *ᵥ e ω)) := by
  intro y lU lE
  have hlU : 0 < lU := by dsimp [lU]; positivity
  have hlE : 0 < lE := by dsimp [lE]; positivity
  obtain ⟨hs1,hi1,_,_⟩ := BalancedCrossedFixedSpectrum.block_properties (rows m) (fun _ ↦ hm) (3*s)
    (by omega) () (slopeColumn m s) (slope_orth m s)
  have hU := block_law P e hme he hmean (rowBlock m s) (hs1 _) (hi1 _) lU hlU
    (by rw [hcov,cov_rowBlock m s hm hs,groupSize_rows m s hm]) (design m s)
    (rowBlock_design m s hm hs) β
  have hEb := block_law P e hme he hmean (E m s) (E_projector m s).1 (E_projector m s).2 lE hlE
    (by rw [hcov,cov_E m s hm hs]) (design m s) (E_design m s hm hs) β
  have hHb := block_law P e hme he hmean (H m s) (H_projector m s hm hs).1 (H_projector m s hm hs).2 t ht
    (by rw [hcov,cov_H m s hm hs]) (design m s) (H_design m s hm hs) β
  refine ⟨hU.1,hEb.1,hHb.1,?_,?_⟩
  · intro ω
    rw [factor_energy,← OmittedSlopeSampling.projection_energy (rowBlock m s)
      (hs1 (Sum.inr (Sum.inl ()))) (hi1 (Sum.inr (Sum.inl ())))]
    exact hU.2 ω
  · intro ω
    rw [error_energy m s hm hs]
    exact congrArg₂ (· + ·) (hEb.2 ω) (hHb.2 ω)

/-! ### The normalized quadratic contrast (VN) -/

/-- Column profile vectors. -/
noncomputable def qcol (s : ℕ) : Matrix (Fin (3*s)) Unit ℝ := Matrix.of (fun j _ ↦ 3*(profile s j)^2-2)
noncomputable def xcol (s : ℕ) : Matrix (Fin (3*s)) Unit ℝ := Matrix.of (fun j _ ↦ profile s j)

theorem cells_card : (Fintype.card (BalancedDesign.Cells (rows m)) : ℝ)=m := by
  simp [BalancedDesign.Cells,Fintype.card_pi]

/-- Column sums of any within-cell column: m copies of each column value. -/
theorem colInc_within (w : Fin (3*s) → ℝ) :
    (colInc m s).transpose*within (rows m) (3*s) w=(m : ℝ) • Matrix.of (fun j (_ : Unit) ↦ w j) := by
  ext j u
  simp only [Matrix.mul_apply,Matrix.transpose_apply,within,colInc,Fintype.sum_prod_type,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  rw [cells_card m]

theorem rowInc_within (w : Fin (3*s) → ℝ) (hw : ∑ j, w j=0) :
    (rowInc m s).transpose*within (rows m) (3*s) w=0 :=
  intercept_within (rows m) (3*s) w hw ()

theorem col_gram (w : Fin (3*s) → ℝ) :
    (Matrix.of (fun j (_ : Unit) ↦ w j)).transpose*Matrix.of (fun j (_ : Unit) ↦ w j)=
      (∑ j, (w j)^2) • (1 : Matrix Unit Unit ℝ) := by
  ext a b
  cases a; cases b
  simp [Matrix.mul_apply,pow_two]

/-- Expansion of an (OC) quadratic form along the three variance terms. -/
theorem quad_expand (t u tau : ℝ) (a : Matrix (OObs m s) Unit ℝ) :
    a.transpose*ocCovariance m s t u tau*a=t • (a.transpose*a)+
      u • (((rowInc m s).transpose*a).transpose*((rowInc m s).transpose*a))+
      tau • (((colInc m s).transpose*a).transpose*((colInc m s).transpose*a)) := by
  rw [ocCovariance_eq]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

/-- Exact quadratic form of the (OC) covariance: 2n(t + m tau). -/
theorem quadratic_form (t u tau : ℝ) :
    (quadratic (rows m) s).transpose*ocCovariance m s t u tau*quadratic (rows m) s=
      (2*(Fintype.card (OObs m s) : ℝ)*(t+m*tau)) • (1 : Matrix Unit Unit ℝ) := by
  rw [quad_expand,energy (rows m) s,quadratic,rowInc_within m s _ (sum_quadratic s),
    colInc_within m s,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,col_gram,
    quadratic_energy s]
  simp only [Matrix.transpose_zero,Matrix.zero_mul,smul_zero,add_zero,smul_smul,← add_smul]
  congr 1
  have hc : (Fintype.card (Obs (rows m) (3*s)) : ℝ)=(m : ℝ)*(3*s) := by
    rw [card_obs]; push_cast; ring
  rw [hc]
  ring

include hm hs in
/-- (VN): the normalized quadratic contrast has law N(0, sigma^2 + m tau^2),
for any fixed coefficients (including beta = 0). -/
theorem numerator_law (P : Measure Ω) [IsProbabilityMeasure P]
    (t u tau : ℝ) (ht : 0 ≤ t) (htau : 0 ≤ tau)
    (e : Ω → OObs m s → ℝ) (he : HasGaussianLaw e P)
    (hmean : ∀ i, (∫ ω, e ω i ∂P)=0)
    (hcov : covarianceMatrix e P=ocCovariance m s t u tau) (β : Unit ⊕ Unit → ℝ) :
    HasLaw (fun ω ↦ ((quadratic (rows m) s).transpose *ᵥ (design m s *ᵥ β+e ω)) ()/
      Real.sqrt (2*(Fintype.card (OObs m s) : ℝ)))
      (gaussianReal 0 (Real.toNNReal (t+m*tau))) P := by
  have : Nonempty (OObs m s) := ⟨(fun _ ↦ ⟨0,hm⟩,⟨0,by omega⟩)⟩
  have hmz : (quadratic (rows m) s).transpose*design m s=0 :=
    mean_zero (rows m) (fun _ ↦ hm) s hs ()
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hmz,Matrix.zero_mulVec,zero_add]
  let A := (quadratic (rows m) s).transpose
  have hg := (matrix_gaussian e he A).eval ()
  have hc := matrix_cross_covariance e (fun i ↦ (he.eval i).memLp_two) A A () ()
  have ha : A*covarianceMatrix e P*A.transpose=
      (2*(Fintype.card (OObs m s) : ℝ)*(t+m*tau)) • (1 : Matrix Unit Unit ℝ) := by
    dsimp [A]
    rw [Matrix.transpose_transpose,hcov]
    exact quadratic_form m s t u tau
  have hmA := matrix_centered e (fun i ↦ (he.eval i).integrable) hmean A ()
  have hv : Var[fun ω ↦ (A *ᵥ e ω) ();P]=2*(Fintype.card (OObs m s) : ℝ)*(t+m*tau) := by
    rw [ha] at hc
    simpa only [covariance_self hg.aemeasurable,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
      mul_one] using hc
  have hlaw : HasLaw (fun ω ↦ (A *ᵥ e ω) ())
      (gaussianReal 0 (Real.toNNReal (2*(Fintype.card (OObs m s) : ℝ)*(t+m*tau)))) P := by
    refine ⟨hg.aemeasurable,?_⟩
    rw [hg.map_eq_gaussianReal,hmA,hv]
  have hN : (0 : ℝ) < 2*(Fintype.card (OObs m s) : ℝ) := by
    exact mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hl := gaussianReal_div_const hlaw (Real.sqrt (2*(Fintype.card (OObs m s) : ℝ)))
  have hvv : Real.toNNReal (2*(Fintype.card (OObs m s) : ℝ)*(t+m*tau))/
      (NNReal.mk ((Real.sqrt (2*(Fintype.card (OObs m s) : ℝ)))^2) (sq_nonneg _))=
      Real.toNNReal (t+m*tau) := by
    have htm : 0 ≤ t+m*tau := by positivity
    apply NNReal.coe_injective
    change ((2*(Fintype.card (OObs m s) : ℝ)*(t+m*tau)).toNNReal : ℝ)/
      (Real.sqrt (2*(Fintype.card (OObs m s) : ℝ)))^2=((t+m*tau).toNNReal : ℝ)
    simp only [Real.toNNReal_of_nonneg htm,Real.toNNReal_of_nonneg (mul_nonneg hN.le htm),
      NNReal.coe_mk,Real.sq_sqrt hN.le]
    exact mul_div_cancel_left₀ _ hN.ne'
  simpa only [zero_div,hvv] using hl

/-! ### The fitted slope -/

/-- Exact quadratic form of the fitted slope column. -/
theorem slope_quadratic (t u tau : ℝ) :
    (slopeColumn m s).transpose*ocCovariance m s t u tau*slopeColumn m s=
      (t*(2*(m : ℝ)*s)+tau*((m : ℝ)^2*(2*s))) • (1 : Matrix Unit Unit ℝ) := by
  rw [quad_expand]
  rw [show (slopeColumn m s).transpose*slopeColumn m s=
      ((Fintype.card (BalancedDesign.Cells (rows m)) : ℝ)*(∑ j, (profile s j)^2)) • 1 from
    OmittedSlopeGeometry.within_gram (rows m) (3*s) (profile s)]
  rw [slopeColumn,rowInc_within m s _ (sum_profile s),colInc_within m s]
  simp only [Matrix.transpose_zero,Matrix.zero_mul,smul_zero,add_zero,Matrix.transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,col_gram,sum_profile_sq,smul_smul,← add_smul,cells_card m]
  congr 1
  ring

include hm hs in
/-- The actual fitted slope at every feasible working fit is nonzero almost
surely, for any true slope including zero. -/
theorem slope_nonzero (P : Measure Ω) [IsProbabilityMeasure P]
    (t u tau : ℝ) (ht : 0 < t) (htau : 0 ≤ tau)
    (e : Ω → OObs m s → ℝ) (he : HasGaussianLaw e P)
    (hmean : ∀ i, (∫ ω, e ω i ∂P)=0)
    (hcov : covarianceMatrix e P=ocCovariance m s t u tau) (β : Unit ⊕ Unit → ℝ)
    (fitt : Ω → ℝ) (fitL : Ω → ℝ) (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω, fitt ω ≤ fitL ω) :
    ∀ᵐ ω ∂P, ScalarFRankLaw.coefficients (rows m) s (fitt ω) (fun _ ↦ fitL ω)
      (design m s *ᵥ β+e ω) (Sum.inr ())≠0 := by
  let B : Matrix Unit (OObs m s) ℝ := (slopeColumn m s).transpose
  have hg := (matrix_gaussian e he B).eval ()
  have hc := matrix_cross_covariance e (fun i ↦ (he.eval i).memLp_two) B B () ()
  have hBt : B.transpose=slopeColumn m s := Matrix.transpose_transpose _
  rw [hcov,hBt,slope_quadratic m s t u tau] at hc
  have hmA := matrix_centered e (fun i ↦ (he.eval i).integrable) hmean B ()
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hpos : 0 < t*(2*(m : ℝ)*s)+tau*((m : ℝ)^2*(2*s)) := by positivity
  have hv : Var[fun ω ↦ (B *ᵥ e ω) ();P]=t*(2*(m : ℝ)*s)+tau*((m : ℝ)^2*(2*s)) := by
    simpa only [covariance_self hg.aemeasurable,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
      mul_one] using hc
  have hlaw : HasLaw (fun ω ↦ (B *ᵥ e ω) ())
      (gaussianReal 0 (Real.toNNReal (t*(2*(m : ℝ)*s)+tau*((m : ℝ)^2*(2*s))))) P := by
    refine ⟨hg.aemeasurable,?_⟩
    rw [hg.map_eq_gaussianReal,hmA,hv]
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.mpr hpos).ne'
  have hE : profileEnergy (rows m) (3*s) (profile s)=2*(m : ℝ)*s := by
    rw [profileEnergy,sum_profile_sq,cells_card m]; ring
  have hEpos : 0 < 2*(m : ℝ)*s := by positivity
  let c := -(β (Sum.inr ()))*(2*(m : ℝ)*s)
  have hz := hlaw.measure_eq (p := fun x : ℝ ↦ x=c) (measurableSet_singleton c)
  have hzero : P {ω | (B *ᵥ e ω) ()=c}=0 := by
    simpa only [Set.ofPred_eq_eq_singleton,measure_singleton] using hz
  rw [ae_iff]
  apply measure_mono_null _ hzero
  intro ω hω
  simp only [Set.mem_ofPred_eq,not_not] at hω ⊢
  have hfe := OmittedSlopeCoefficientMoments.fitted_error (rows m) (fun _ ↦ hm) (3*s) (by omega)
    (profile s) (sum_profile s) (OmittedSlopeGeometry.repeated_energy_positive s hs) ()
    (fitt ω) (hft ω) (fun _ ↦ fitL ω) (fun _ ↦ hfeasible ω) β (e ω)
  have hx := congrFun hfe (Sum.inr ())
  simp only [Pi.sub_apply] at hx
  have hAe : (averages (rows m) (3*s) (profile s) *ᵥ e ω) (Sum.inr ())=
      (B *ᵥ e ω) ()/(2*(m : ℝ)*s) := by
    simp only [Matrix.mulVec,dotProduct,averages,Sum.elim_inr,B,Matrix.transpose_apply,slopeColumn,
      within,hE,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (GLSProjections.estimator (design m s) (BalancedCrossedLikelihood.covariance (rows m) (3*s)
    (fitt ω) (fun _ ↦ fitL ω)) *ᵥ (design m s *ᵥ β+e ω)) (Sum.inr ())=0 at hω
  unfold design slopeColumn at hω
  rw [hAe] at hx
  have h1 : (B *ᵥ e ω) ()/(2*(m : ℝ)*s)=-β (Sum.inr ()) := by linarith
  field_simp at h1
  change (B *ᵥ e ω) ()=-(β (Sum.inr ()))*(2*(m : ℝ)*s)
  linarith

end ScalarFOCSampling
end ResidualProcesses

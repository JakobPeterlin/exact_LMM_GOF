import ResidualProcesses.OmittedSlopeGeometry

/-! Geometry of model (OC): m rows, k=3s columns with k/3 columns at each
profile -1,0,1, a fitted row random intercept with fixed columns 1,x, and an
omitted crossed column intercept. The fitted error block of the one-level
working model splits into the column-contrast block E (rank k-2, covariance
eigenvalue t+m tau) and pure error H (rank (m-1)(k-1), eigenvalue t). The row
block is an eigenspace with eigenvalue t+k u. All identities are derived from
the actual incidence columns. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFOCGeometry
open BalancedCrossedCounts RepeatedProfileDesign ProjectorFixedSplit BalancedIncidenceProjection
open BalancedCrossedFixedSpectrum

/-- One fitted grouping factor (the rows). -/
abbrev rows (m : ℕ) : Unit → ℕ := fun _ ↦ m

/-- Observations: rows times the 3s columns. -/
abbrev OObs (m s : ℕ) := Obs (rows m) (3*s)

/-- Fitted fixed slope column x. -/
noncomputable def slopeColumn (m s : ℕ) : Matrix (OObs m s) Unit ℝ := within (rows m) (3*s) (profile s)

/-- Fitted fixed design [1,x]. -/
noncomputable def design (m s : ℕ) : Matrix (OObs m s) (Unit ⊕ Unit) ℝ :=
  BalancedFixedSpace.design (slopeColumn m s)

/-- Omitted column-intercept incidence. -/
noncomputable def colInc (m s : ℕ) : Matrix (OObs m s) (Fin (3*s)) ℝ :=
  fun i j ↦ if i.2=j then 1 else 0

/-- Row incidence of the fitted factor. -/
noncomputable def rowInc (m s : ℕ) : Matrix (OObs m s) (Fin m) ℝ :=
  incidence (BalancedCrossedSpectrum.groups (rows m) (3*s)) ()

/-- The (OC) covariance: t I + u Z_U Z_U' + tau Z_V Z_V'. -/
noncomputable def ocCovariance (m s : ℕ) (t u tau : ℝ) : Matrix (OObs m s) (OObs m s) ℝ :=
  BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (rows m) (3*s)) t (fun _ ↦ u)+
    tau • (colInc m s*(colInc m s).transpose)

theorem ocCovariance_eq (m s : ℕ) (t u tau : ℝ) :
    ocCovariance m s t u tau=t • 1+u • (rowInc m s*(rowInc m s).transpose)+
      tau • (colInc m s*(colInc m s).transpose) := by
  simp [ocCovariance,BalancedIncidenceProjection.covariance,rowInc]

/-- Row block and error block of the actual one-level working fit. -/
noncomputable def rowBlock (m s : ℕ) : Matrix (OObs m s) (OObs m s) ℝ :=
  blocks (rows m) (3*s) (slopeColumn m s) (Sum.inr (Sum.inl ()))
noncomputable def errorBlock (m s : ℕ) : Matrix (OObs m s) (OObs m s) ℝ :=
  blocks (rows m) (3*s) (slopeColumn m s) (Sum.inr (Sum.inr ()))

/-- Column-constant projection, column-contrast block E and pure error H. -/
noncomputable def Pcol (m s : ℕ) : Matrix (OObs m s) (OObs m s) ℝ := fixedProjection (colInc m s)
noncomputable def E (m s : ℕ) : Matrix (OObs m s) (OObs m s) ℝ := Pcol m s-fixedProjection (design m s)
noncomputable def H (m s : ℕ) : Matrix (OObs m s) (OObs m s) ℝ := errorBlock m s-E m s

section
variable (m s : ℕ)

theorem card_obs : Fintype.card (OObs m s)=m*(3*s) := by
  simp [OObs,Obs,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi]

/-- Sums over the row coordinate of the one-factor cells. -/
theorem row_fun_sum (f : Fin m → ℝ) :
    (∑ c : BalancedDesign.Cells (rows m), f (c ())) = ∑ a : Fin m, f a := by
  exact Fintype.sum_equiv (Equiv.funUnique Unit (Fin m)) _ _ (fun _ ↦ rfl)

theorem colInc_gram : (colInc m s).transpose*colInc m s=(m : ℝ) • 1 := by
  ext j j'
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have hin : ∀ c : BalancedDesign.Cells (rows m), (∑ y : Fin (3*s),
      (colInc m s).transpose j (c,y)*colInc m s (c,y) j')=if j=j' then 1 else 0 := by
    intro c
    simp only [Matrix.transpose_apply,colInc]
    by_cases h : j=j'
    · subst h
      simp
    · simp only [h,ite_false]
      apply Finset.sum_eq_zero
      intro y _
      by_cases h1 : y=j
      · subst h1
        simp [h]
      · simp [h1]
  simp only [hin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul]
  have hc : (Fintype.card (BalancedDesign.Cells (rows m)) : ℝ)=m := by
    simp [BalancedDesign.Cells,Fintype.card_pi]
  rw [hc]

/-- Column coefficients of the fitted fixed columns. -/
noncomputable def colCoef : Matrix (Fin (3*s)) (Unit ⊕ Unit) ℝ :=
  fun j f ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ profile s j) f

theorem design_factor : design m s=colInc m s*colCoef s := by
  ext i f
  simp only [Matrix.mul_apply,colInc,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rcases f with ⟨⟩ | ⟨⟩
  · simp [design,BalancedFixedSpace.design,BalancedFixedSpace.intercept,colCoef]
  · simp [design,BalancedFixedSpace.design,slopeColumn,within,colCoef]

theorem Pcol_design : Pcol m s*design m s=design m s := by
  rw [design_factor,← Matrix.mul_assoc,Pcol,fixed_design]

theorem Pcol_symm : (Pcol m s).transpose=Pcol m s := fixed_symmetric _
theorem Pcol_idem : Pcol m s*Pcol m s=Pcol m s := fixed_idempotent _

theorem E_projector : (E m s).transpose=E m s ∧ E m s*E m s=E m s :=
  remaining_projector _ (Pcol_symm m s) (Pcol_idem m s) _ (Pcol_design m s)

end

section
variable (m s : ℕ) (hm : 0 < m) (hs : 0 < s)
include hm hs

omit hm hs in
theorem profile_sum_zero : (∑ j, profile s j)=0 := sum_profile s

omit hm hs in
theorem slope_orth : ∀ l, (incidence (BalancedCrossedSpectrum.groups (rows m) (3*s)) l).transpose*
    slopeColumn m s=0 := fun l ↦ intercept_within (rows m) (3*s) _ (sum_profile s) l

theorem design_injective : Function.Injective (design m s).mulVec :=
  OmittedSlopeGeometry.design_injective (rows m) (fun _ ↦ hm) (3*s) (by omega) _ (sum_profile s)
    (OmittedSlopeGeometry.repeated_energy_positive s hs) ()

omit hs in
theorem Pcol_projection : Pcol m s=(m : ℝ)⁻¹ • (colInc m s*(colInc m s).transpose) :=
  ScaledGramProjection.projection _ _ (by exact_mod_cast hm) (colInc_gram m s)

omit hs in
theorem colInc_cov : colInc m s*(colInc m s).transpose=(m : ℝ) • Pcol m s :=
  ScaledGramProjection.covariance _ _ (by exact_mod_cast hm) (colInc_gram m s)

omit hs in
theorem Pcol_rank : (Pcol m s).rank=3*s := by
  rw [Pcol,ScaledGramProjection.rank _ _ (by exact_mod_cast hm) (colInc_gram m s),Fintype.card_fin]

/-- Exact column-contrast rank k-2. -/
theorem E_rank : (E m s).rank+2=3*s := by
  have h := remaining_rank _ (Pcol_symm m s) (Pcol_idem m s) _ (Pcol_design m s)
    (design_injective m s hm hs)
  rw [Pcol_rank m s hm] at h
  simpa [E] using h

/-- The column incidence annihilates centred row contrasts. -/
theorem colInc_rowBlock : (colInc m s).transpose*rowBlock m s=0 := by
  have hk : groupSize (rows m) (3*s) ()=(3*s : ℕ) := by
    simp only [groupSize,card_obs]
    push_cast
    field_simp
  have hn : (Fintype.card (OObs m s) : ℝ)=(m : ℝ)*(3*s : ℕ) := by
    rw [card_obs]; push_cast; ring
  have hm' : (m : ℝ)≠0 := by exact_mod_cast hm.ne'
  have hs' : ((3*s : ℕ) : ℝ)≠0 := by exact_mod_cast (show 0 < 3*s by omega).ne'
  ext j i'
  simp only [rowBlock,blocks,Sum.elim_inr,Sum.elim_inl,centered,Matrix.sub_apply,
    Matrix.mul_apply,Matrix.transpose_apply,colInc,Matrix.zero_apply,average,constant,
    BalancedCrossedSpectrum.groups,Fintype.sum_prod_type,ite_mul,one_mul,zero_mul]
  rw [hk,hn]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h1 : (∑ c : BalancedDesign.Cells (rows m), if c ()=i'.1 () then ((3*s : ℕ) : ℝ)⁻¹ else 0)=
      ((3*s : ℕ) : ℝ)⁻¹ := by
    rw [row_fun_sum m (fun a ↦ if a=i'.1 () then ((3*s : ℕ) : ℝ)⁻¹ else 0)]
    simp
  have h2 : (∑ _c : BalancedDesign.Cells (rows m), ((m : ℝ)*((3*s : ℕ) : ℝ))⁻¹)=
      ((3*s : ℕ) : ℝ)⁻¹ := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have : (Fintype.card (BalancedDesign.Cells (rows m)) : ℝ)=m := by
      simp [BalancedDesign.Cells,Fintype.card_pi]
    rw [this]
    field_simp
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact h1.trans h2.symm

theorem Pcol_rowBlock : Pcol m s*rowBlock m s=0 := by
  rw [Pcol_projection m s hm,Matrix.smul_mul,Matrix.mul_assoc,colInc_rowBlock m s hm hs,
    Matrix.mul_zero,smul_zero]

theorem rowBlock_Pcol : rowBlock m s*Pcol m s=0 := by
  have hs1 := (BalancedCrossedFixedSpectrum.block_properties (rows m) (fun _ ↦ hm) (3*s) (by omega) ()
    (slopeColumn m s) (slope_orth m s)).1 (Sum.inr (Sum.inl ()))
  have h := congrArg Matrix.transpose (Pcol_rowBlock m s hm hs)
  simpa only [Matrix.transpose_mul,Pcol_symm,Matrix.transpose_zero,rowBlock,hs1] using h

omit hm hs in
/-- The fitted projections inside the column-constant space. -/
theorem Pcol_fixed : Pcol m s*fixedProjection (design m s)=fixedProjection (design m s) :=
  (fixed_inside _ (Pcol_symm m s) _ (Pcol_design m s)).1

theorem Pcol_errorBlock : Pcol m s*errorBlock m s=E m s := by
  have : Nonempty (OObs m s) := ⟨(fun _ ↦ ⟨0,hm⟩,⟨0,by omega⟩)⟩
  have hp := BalancedFixedSpace.design_projection (I := OObs m s) Fintype.card_pos (slopeColumn m s)
    (within_space (rows m) (fun _ ↦ hm) (3*s) (by omega) () _ (slope_orth m s)).1
  have hc : Pcol m s*(constant : Matrix (OObs m s) (OObs m s) ℝ)=constant := by
    have h := Pcol_fixed m s
    rw [design,hp,Matrix.mul_add] at h
    have hx : Pcol m s*fixedProjection (slopeColumn m s)=fixedProjection (slopeColumn m s) := by
      have hPX : Pcol m s*slopeColumn m s=slopeColumn m s := by
        have hd := Pcol_design m s
        ext i u
        have h2 := congrFun (congrFun hd i) (Sum.inr u)
        simp only [Matrix.mul_apply,design,BalancedFixedSpace.design,Matrix.fromCols_apply_inr] at h2
        simpa only [Matrix.mul_apply] using h2
      exact (fixed_inside _ (Pcol_symm m s) _ hPX).1
    rw [hx] at h
    exact add_right_cancel h
  have hx : Pcol m s*fixedProjection (slopeColumn m s)=fixedProjection (slopeColumn m s) := by
    have h := Pcol_fixed m s
    rw [design,hp,Matrix.mul_add,hc] at h
    exact add_left_cancel h
  change Pcol m s*(complement (BalancedCrossedSpectrum.groups (rows m) (3*s)) (groupSize (rows m) (3*s))-
    fixedProjection (slopeColumn m s))=E m s
  have hrow : (∑ l, centered (BalancedCrossedSpectrum.groups (rows m) (3*s)) (groupSize (rows m) (3*s)) l)=
      rowBlock m s := by
    simp [rowBlock,blocks]
  rw [Matrix.mul_sub,complement,hrow,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,hc,
    Pcol_rowBlock m s hm hs,hx,E,design,hp]
  abel

theorem errorBlock_props : (errorBlock m s).transpose=errorBlock m s ∧
    errorBlock m s*errorBlock m s=errorBlock m s := by
  obtain ⟨hs1,hi1,_,_⟩ := BalancedCrossedFixedSpectrum.block_properties (rows m) (fun _ ↦ hm) (3*s)
    (by omega) () (slopeColumn m s) (slope_orth m s)
  exact ⟨hs1 _,hi1 _⟩

theorem E_errorBlock : E m s*errorBlock m s=E m s ∧ errorBlock m s*E m s=E m s := by
  have hP := Pcol_errorBlock m s hm hs
  have hT := errorBlock_props m s hm hs
  have h1 : E m s*errorBlock m s=E m s := by
    rw [← hP,Matrix.mul_assoc,hT.2]
  refine ⟨h1,?_⟩
  have h := congrArg Matrix.transpose h1
  simpa only [Matrix.transpose_mul,(E_projector m s).1,hT.1] using h

theorem H_projector : (H m s).transpose=H m s ∧ H m s*H m s=H m s := by
  have hT := errorBlock_props m s hm hs
  have hE := E_projector m s
  have hET := E_errorBlock m s hm hs
  constructor
  · simp only [H,Matrix.transpose_sub,hT.1,hE.1]
  · simp only [H,Matrix.sub_mul,Matrix.mul_sub,hT.2,hET.1,hET.2,hE.2]
    abel

theorem E_H : E m s*H m s=0 := by
  simp only [H,Matrix.mul_sub,(E_errorBlock m s hm hs).1,(E_projector m s).2,sub_self]

theorem H_E : H m s*E m s=0 := by
  have h := congrArg Matrix.transpose (E_H m s hm hs)
  simpa only [Matrix.transpose_mul,(E_projector m s).1,(H_projector m s hm hs).1,
    Matrix.transpose_zero] using h

omit hm hs in
theorem errorBlock_split : errorBlock m s=E m s+H m s := by
  simp [H]

/-- Covariance action on the row block: eigenvalue t + k u. -/
theorem cov_rowBlock (t u tau : ℝ) :
    ocCovariance m s t u tau*rowBlock m s=(t+groupSize (rows m) (3*s) ()*u) • rowBlock m s := by
  have h := BalancedCrossedFixedSpectrum.covariance_actions (rows m) (fun _ ↦ hm) (3*s) (by omega) ()
    (slopeColumn m s) (slope_orth m s) t (fun _ ↦ u) (Sum.inr (Sum.inl ()))
  rw [ocCovariance,Matrix.add_mul,Matrix.smul_mul,colInc_cov m s hm,Matrix.smul_mul,
    Pcol_rowBlock m s hm hs]
  simpa [rowBlock,eigenvalues] using h

/-- Covariance action on the error block. -/
theorem cov_errorBlock (t u tau : ℝ) :
    ocCovariance m s t u tau*errorBlock m s=t • errorBlock m s+(tau*m) • E m s := by
  have h := BalancedCrossedFixedSpectrum.covariance_actions (rows m) (fun _ ↦ hm) (3*s) (by omega) ()
    (slopeColumn m s) (slope_orth m s) t (fun _ ↦ u) (Sum.inr (Sum.inr ()))
  rw [ocCovariance,Matrix.add_mul,Matrix.smul_mul,colInc_cov m s hm,Matrix.smul_mul,
    Pcol_errorBlock m s hm hs,smul_smul]
  simp only [eigenvalues,Sum.elim_inr] at h
  rw [show (BalancedIncidenceProjection.covariance (BalancedCrossedSpectrum.groups (rows m) (3*s)) t
    (fun _ ↦ u))*errorBlock m s=t • errorBlock m s from h]

/-- Column-contrast eigenvalue t + m tau. -/
theorem cov_E (t u tau : ℝ) : ocCovariance m s t u tau*E m s=(t+tau*m) • E m s := by
  have hET := E_errorBlock m s hm hs
  calc
    _ = ocCovariance m s t u tau*(errorBlock m s*E m s) := by rw [hET.2]
    _ = (ocCovariance m s t u tau*errorBlock m s)*E m s := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by
      rw [cov_errorBlock m s hm hs,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,hET.2,
        (E_projector m s).2,add_smul]

/-- Pure-error eigenvalue t. -/
theorem cov_H (t u tau : ℝ) : ocCovariance m s t u tau*H m s=t • H m s := by
  rw [H,Matrix.mul_sub,cov_errorBlock m s hm hs,cov_E m s hm hs,add_smul,smul_sub]
  abel

/-- E and H annihilate the fitted fixed design. -/
theorem E_design : E m s*design m s=0 := by
  have hT : errorBlock m s*design m s=0 :=
    BalancedCrossedSampling.residual_mean_zero (rows m) (fun _ ↦ hm) (3*s) (by omega) ()
      (slopeColumn m s) (slope_orth m s) (Sum.inr ())
  rw [← Pcol_errorBlock m s hm hs,Matrix.mul_assoc,hT,Matrix.mul_zero]

theorem H_design : H m s*design m s=0 := by
  have hT : errorBlock m s*design m s=0 :=
    BalancedCrossedSampling.residual_mean_zero (rows m) (fun _ ↦ hm) (3*s) (by omega) ()
      (slopeColumn m s) (slope_orth m s) (Sum.inr ())
  rw [H,Matrix.sub_mul,hT,E_design m s hm hs,sub_self]

theorem rowBlock_design : rowBlock m s*design m s=0 :=
  BalancedCrossedSampling.residual_mean_zero (rows m) (fun _ ↦ hm) (3*s) (by omega) ()
    (slopeColumn m s) (slope_orth m s) (Sum.inl ())

/-- Exact error degrees n-m-1. -/
theorem errorBlock_dimension :
    OrthogonalBlockBasis.dimension (errorBlock m s)+1+m=m*(3*s) := by
  have h := BalancedCrossedFixedSpectrum.error_dimension (rows m) (fun _ ↦ hm) (3*s) (by omega) ()
    (slopeColumn m s) (slope_orth m s)
    (OmittedSlopeGeometry.design_injective (rows m) (fun _ ↦ hm) (3*s) (by omega) _ (sum_profile s)
      (OmittedSlopeGeometry.repeated_energy_positive s hs) ())
  rw [card_obs] at h
  simp only [Fintype.card_unit,Fintype.sum_unique] at h
  change OrthogonalBlockBasis.dimension (errorBlock m s)+1+1+(m-1)=m*(3*s) at h
  omega

theorem rowBlock_dimension : OrthogonalBlockBasis.dimension (rowBlock m s)=m-1 :=
  BalancedCrossedFixedSpectrum.factor_dimension (rows m) (fun _ ↦ hm) (3*s) (by omega) _ ()

theorem E_dimension : OrthogonalBlockBasis.dimension (E m s)+2=3*s := by
  rw [OrthogonalBlockBasis.dimension_rank _ (E_projector m s).1 (E_projector m s).2]
  exact E_rank m s hm hs

/-- Exact pure-error dimension (m-1)(k-1). -/
theorem H_dimension : OrthogonalBlockBasis.dimension (H m s)+1=(m-1)*(3*s-1)+1 := by
  have hT := errorBlock_props m s hm hs
  have hE := E_projector m s
  have hH := H_projector m s hm hs
  have htr : (H m s).trace=(errorBlock m s).trace-(E m s).trace := by
    rw [H,Matrix.trace_sub]
  rw [PredictionMatrices.projection_trace_rank _ hH.2,PredictionMatrices.projection_trace_rank _ hT.2,
    PredictionMatrices.projection_trace_rank _ hE.2] at htr
  have hd := errorBlock_dimension m s hm hs
  have he := E_rank m s hm hs
  rw [OrthogonalBlockBasis.dimension_rank _ hT.1 hT.2] at hd
  rw [OrthogonalBlockBasis.dimension_rank _ hH.1 hH.2]
  have hreal : ((H m s).rank : ℝ)+(E m s).rank=(errorBlock m s).rank := by linarith
  have hnat : (H m s).rank+(E m s).rank=(errorBlock m s).rank := by exact_mod_cast hreal
  have h3 : 1 ≤ 3*s := by omega
  have hm1 : 1 ≤ m := hm
  zify [h3,hm1] at hnat hd he ⊢
  linear_combination hnat+hd-he

end

end ScalarFOCGeometry
end ResidualProcesses

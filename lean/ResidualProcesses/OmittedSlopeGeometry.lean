import ResidualProcesses.RepeatedProfileDesign
import ResidualProcesses.ScaledGramProjection
import ResidualProcesses.BalancedCrossedSampling

/-! The omitted-slope projections on original complete-cross observations.
All subspace and rank premises are derived from the native incidence and
profile columns. This is the geometric part of (OS), not its full inference. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeGeometry
open BalancedCrossedCounts BalancedCrossedSpectrum BalancedIncidenceProjection
open ProjectorFixedSplit RepeatedProfileDesign
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def slopeScale (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) : ℝ :=
  ((Fintype.card (BalancedDesign.Cells m) : ℝ)/(m l : ℝ))*(∑ j, (x j)^2)
noncomputable def E (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) :
    Matrix (Obs m rep) (Obs m rep) ℝ :=
  fixedProjection (groupSlope m rep x l)-fixedProjection (within m rep x)
noncomputable def H (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) :
    Matrix (Obs m rep) (Obs m rep) ℝ :=
  complement (groups m rep) (groupSize m rep)-fixedProjection (groupSlope m rep x l)
noncomputable def R (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) :
    Matrix (Obs m rep) (Obs m rep) ℝ :=
  complement (groups m rep) (groupSize m rep)-fixedProjection (within m rep x)

/-- The actual profile Gram matrix retains the total repeated-cell count. -/
theorem within_gram (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) :
    (within m rep x).transpose*within m rep x=
      ((Fintype.card (BalancedDesign.Cells m) : ℝ)*(∑ j, (x j)^2)) • 1 := by
  ext a b
  cases a
  cases b
  simp [Matrix.mul_apply,within,Fintype.sum_prod_type,pow_two]

/-- A nonzero native profile gives a genuine full-rank fixed slope. -/
theorem within_injective (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (x : Fin rep → ℝ)
    (hx : 0 < ∑ j, (x j)^2) : Function.Injective (within m rep x).mulVec := by
  letI : Nonempty (BalancedDesign.Cells m) := ⟨fun l ↦ ⟨0,hm l⟩⟩
  exact ScaledGramProjection.injective _ _
    (mul_pos (by exact_mod_cast Fintype.card_pos) hx) (within_gram m rep x)

/-- The omitted column scale is positive from the actual profile energy. -/
theorem slopeScale_positive (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (x : Fin rep → ℝ)
    (hx : 0 < ∑ j, (x j)^2) (l : L) : 0 < slopeScale m rep x l := by
  letI : Nonempty (BalancedDesign.Cells m) := ⟨fun l ↦ ⟨0,hm l⟩⟩
  exact mul_pos (div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hm l)) hx

/-- Exact normalization of the original omitted group-slope projection. -/
theorem slope_projection (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (x : Fin rep → ℝ)
    (hx : 0 < ∑ j, (x j)^2) (l : L) :
    fixedProjection (groupSlope m rep x l)=
      (slopeScale m rep x l)⁻¹ • (groupSlope m rep x l*(groupSlope m rep x l).transpose) :=
  ScaledGramProjection.projection _ _ (slopeScale_positive m hm rep x hx l) (slope_gram m hm rep x l)

/-- The fitted slope is contained in the actual omitted-slope space. -/
theorem slope_contains_within (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) :
    fixedProjection (groupSlope m rep x l)*within m rep x=within m rep x := by
  conv_lhs => rw [← slope_spans_within m rep x l]
  rw [← Matrix.mul_assoc,fixed_design,slope_spans_within]

/-- The contrast of omitted slope and fixed slope is an orthogonal projector. -/
theorem E_projector (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) :
    (E m rep x l).transpose=E m rep x l ∧ E m rep x l*E m rep x l=E m rep x l :=
  remaining_projector _ (fixed_symmetric _) (fixed_idempotent _) _ (slope_contains_within m rep x l)

/-- The native intercept-noise complement contains the omitted design. -/
theorem complement_contains_slope (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) :
    complement (groups m rep) (groupSize m rep)*groupSlope m rep x l=groupSlope m rep x l :=
  (BalancedCrossedFixedSpectrum.within_space m hm rep hrep l _
    (fun r ↦ intercept_slope m rep x hx l r)).2

/-- Removing all omitted slopes from the original complement gives pure error. -/
theorem H_projector (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) :
    (H m rep x l).transpose=H m rep x l ∧ H m rep x l*H m rep x l=H m rep x l := by
  obtain ⟨hs,hi,_,_⟩ := block_properties m hm rep hrep
  exact remaining_projector _ (hs (Sum.inr (Sum.inr ()))) (hi (Sum.inr (Sum.inr ()))) _
    (complement_contains_slope m hm rep hrep x hx l)

/-- The original intercept-model residual projection is exactly the sum of
its omitted-slope contrast and pure-error projections. -/
theorem decomposition (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L) :
    R m rep x=E m rep x l+H m rep x l := by
  unfold R E H
  abel

/-- The omitted contrast removes exactly one fitted slope degree of freedom. -/
theorem E_rank (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (x : Fin rep → ℝ)
    (hx : 0 < ∑ j, (x j)^2) (l : L) : (E m rep x l).rank+1=m l := by
  have hh := remaining_rank _ (fixed_symmetric (groupSlope m rep x l))
    (fixed_idempotent _) _ (slope_contains_within m rep x l) (within_injective m hm rep x hx)
  rw [ScaledGramProjection.rank _ _ (slopeScale_positive m hm rep x hx l) (slope_gram m hm rep x l)] at hh
  simpa only [E,Fintype.card_unit,Fintype.card_fin] using hh

/-- Exact native error degrees, without a separately postulated rank. -/
theorem H_rank (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L) :
    (H m rep x l).rank+m l+1+∑ r, (m r-1)=Fintype.card (Obs m rep) := by
  obtain ⟨hs,hi,_,_⟩ := block_properties m hm rep hrep
  have hh := remaining_rank _ (hs (Sum.inr (Sum.inr ()))) (hi (Sum.inr (Sum.inr ()))) _
    (complement_contains_slope m hm rep hrep x hx l)
    (ScaledGramProjection.injective _ _ (slopeScale_positive m hm rep x hx2 l) (slope_gram m hm rep x l))
  have hd := complement_dimension m hm rep hrep
  rw [OrthogonalBlockBasis.dimension_rank _ (hs (Sum.inr (Sum.inr ()))) (hi (Sum.inr (Sum.inr ())))] at hd
  have hhr : (H m rep x l).rank+m l=(complement (groups m rep) (groupSize m rep)).rank := by
    simpa only [H,blocks,Sum.elim_inr,Fintype.card_fin] using hh
  rw [hhr]
  simpa only [blocks,Sum.elim_inr] using hd

/-- Orthogonality of the two residual pieces follows from actual nesting. -/
theorem orthogonal (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) : E m rep x l*H m rep x l=0 := by
  obtain ⟨hs,_,_,_⟩ := block_properties m hm rep hrep
  have hd : fixedProjection (groupSlope m rep x l)*H m rep x l=0 :=
    (split_orthogonal _ (hs (Sum.inr (Sum.inr ()))) _
      (complement_contains_slope m hm rep hrep x hx l)).1
  have hw := (fixed_inside _ (fixed_symmetric (groupSlope m rep x l)) _
    (slope_contains_within m rep x l)).2
  have he : fixedProjection (within m rep x)*H m rep x l=0 := by
    calc
      _ = (fixedProjection (within m rep x)*fixedProjection (groupSlope m rep x l))*H m rep x l := by rw [hw]
      _ = 0 := by rw [Matrix.mul_assoc,hd,Matrix.mul_zero]
  rw [E,Matrix.sub_mul,hd,he,sub_self]

noncomputable def trueCovariance (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) : Matrix (Obs m rep) (Obs m rep) ℝ :=
  covariance (groups m rep) t u+tau • (groupSlope m rep x l*(groupSlope m rep x l).transpose)

/-- The actual omitted-slope covariance has the inflated eigenvalue on E
and the observation-error eigenvalue on H. -/
theorem covariance_actions (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (u : L → ℝ) (tau : ℝ) :
    trueCovariance m rep x l t u tau*E m rep x l=(t+tau*slopeScale m rep x l) • E m rep x l ∧
    trueCovariance m rep x l t u tau*H m rep x l=t • H m rep x l := by
  obtain ⟨hs,_,_,_⟩ := block_properties m hm rep hrep
  have hcs := covariance_split _ (hs (Sum.inr (Sum.inr ()))) _
    (complement_contains_slope m hm rep hrep x hx l) _ t
    (BalancedCrossedSpectrum.covariance_actions m hm rep hrep t u (Sum.inr (Sum.inr ())))
  have hce := covariance_split _ (fixed_symmetric (groupSlope m rep x l)) _
    (slope_contains_within m rep x l) _ t hcs.1
  have hqe : fixedProjection (groupSlope m rep x l)*E m rep x l=E m rep x l := by
    rw [E,Matrix.mul_sub,fixed_idempotent,
      (fixed_inside _ (fixed_symmetric (groupSlope m rep x l)) _ (slope_contains_within m rep x l)).1]
  have hqh : fixedProjection (groupSlope m rep x l)*H m rep x l=0 :=
    (split_orthogonal _ (hs (Sum.inr (Sum.inr ()))) _
      (complement_contains_slope m hm rep hrep x hx l)).1
  have hg := ScaledGramProjection.covariance _ _ (slopeScale_positive m hm rep x hx2 l) (slope_gram m hm rep x l)
  have hce' : covariance (groups m rep) t u*E m rep x l=t • E m rep x l := hce.2
  constructor
  · change (covariance (groups m rep) t u+tau • _)*E m rep x l=_
    rw [Matrix.add_mul,Matrix.smul_mul,hg,Matrix.smul_mul,hqe,hce',smul_smul,add_smul]
  · change (covariance (groups m rep) t u+tau • _)*H m rep x l=_
    rw [Matrix.add_mul,Matrix.smul_mul,hg,Matrix.smul_mul,hqh,smul_zero,smul_zero,add_zero]
    exact hcs.2

/-- E and H annihilate the actual fixed within-cell slope. -/
theorem slope_annihilated (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) :
    E m rep x l*within m rep x=0 ∧ H m rep x l*within m rep x=0 := by
  have hw := (BalancedCrossedFixedSpectrum.within_space m hm rep hrep l _
    (fun r ↦ intercept_within m rep x hx r)).2
  constructor
  · rw [E,Matrix.sub_mul,slope_contains_within,fixed_design,sub_self]
  · rw [H,Matrix.sub_mul,hw,slope_contains_within,sub_self]

/-- Full rank of the actual intercept and within-profile design follows
from a zero profile mean and positive profile energy. -/
theorem design_injective (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L) :
    Function.Injective (BalancedFixedSpace.design (within m rep x)).mulVec := by
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  have hc := (BalancedCrossedFixedSpectrum.within_space m hm rep hrep l _
    (fun r ↦ intercept_within m rep x hx r)).1
  have hr : GeneralProjection.residualMatrix (BalancedFixedSpace.intercept : Matrix (Obs m rep) Unit ℝ)*within m rep x=within m rep x := by
    rw [BalancedFixedSpace.intercept_residual Fintype.card_pos,Matrix.sub_mul,Matrix.one_mul,hc,sub_zero]
  intro a b hab
  have he := congrArg (fun v ↦ GeneralProjection.residualMatrix (BalancedFixedSpace.intercept : Matrix (Obs m rep) Unit ℝ) *ᵥ v) hab
  simp only [BalancedFixedSpace.design,Matrix.fromCols_mulVec,Matrix.mulVec_add,
    Matrix.mulVec_mulVec,GeneralProjection.residual_matrix_annihilates,Matrix.zero_mulVec,
    zero_add,hr] at he
  have hw := within_injective m hm rep x hx2 he
  have hh : (BalancedFixedSpace.intercept : Matrix (Obs m rep) Unit ℝ) *ᵥ (a ∘ Sum.inl)=
      BalancedFixedSpace.intercept *ᵥ (b ∘ Sum.inl) := by
    apply add_right_cancel (b := within m rep x *ᵥ (b ∘ Sum.inr))
    simpa only [BalancedFixedSpace.design,Matrix.fromCols_mulVec,hw] using hab
  funext j
  rcases j with ⟨⟩ | j
  · have hj := congrFun hh (fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)
    simpa only [BalancedFixedSpace.intercept,Matrix.mulVec,dotProduct,Fintype.sum_unique,
      one_mul,Function.comp_apply] using hj
  · exact congrFun hw j

/-- Both residual blocks remove the complete actual mean [1,x] beta. -/
theorem mean_annihilated (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) :
    E m rep x l*BalancedFixedSpace.design (within m rep x)=0 ∧
      H m rep x l*BalancedFixedSpace.design (within m rep x)=0 := by
  have hz : R m rep x*BalancedFixedSpace.design (within m rep x)=0 :=
    BalancedCrossedSampling.residual_mean_zero m hm rep hrep l _
      (fun r ↦ intercept_within m rep x hx r) (Sum.inr ())
  have ho := orthogonal m hm rep hrep x hx l
  have hep := E_projector m rep x l
  have hhp := H_projector m hm rep hrep x hx l
  have hor : H m rep x l*E m rep x l=0 := by
    simpa only [Matrix.transpose_mul,hep.1,hhp.1,Matrix.transpose_zero] using congrArg Matrix.transpose ho
  have her : E m rep x l*R m rep x=E m rep x l := by
    rw [decomposition m rep x l,Matrix.mul_add,hep.2,ho,add_zero]
  have hhr : H m rep x l*R m rep x=H m rep x l := by
    rw [decomposition m rep x l,Matrix.mul_add,hor,hhp.2,zero_add]
  constructor
  · calc
      _ = (E m rep x l*R m rep x)*BalancedFixedSpace.design (within m rep x) := by rw [her]
      _ = 0 := by rw [Matrix.mul_assoc,hz,Matrix.mul_zero]
  · calc
      _ = (H m rep x l*R m rep x)*BalancedFixedSpace.design (within m rep x) := by rw [hhr]
      _ = 0 := by rw [Matrix.mul_assoc,hz,Matrix.mul_zero]

/-- For the original repeated {-1,0,1} profiles, the random-slope scale is
exactly kappa times the original group size, with kappa=2/3. -/
theorem repeated_slope_scale (m : L → ℕ) (s : ℕ) (l : L) :
    slopeScale m (3*s) (profile s) l=(2/3 : ℝ)*groupSize m (3*s) l := by
  rw [slopeScale,sum_profile_sq]
  simp only [groupSize,Obs,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- The original three-profile fixed column has positive energy for any
positive within-profile replication, including s=1. -/
theorem repeated_energy_positive (s : ℕ) (hs : 0 < s) : 0 < ∑ j, (profile s j)^2 := by
  rw [sum_profile_sq]
  positivity

end OmittedSlopeGeometry
end ResidualProcesses

import ResidualProcesses.OmittedSlopeGeometry
import ResidualProcesses.OrthogonalFixedSplit

/-! Original stacked random-intercept design for complete crossings, with
its actual residual projector. This supplies the native diagnostic bridge. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace BalancedStackedIncidence
open BalancedCrossedCounts BalancedCrossedSpectrum BalancedIncidenceProjection
open GeneralProjection ProjectionGeometry ProjectorFixedSplit
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def interceptCoefficients (m : L → ℕ) (l : L) : Matrix ((r : L) × Fin (m r)) Unit ℝ :=
  fun j _ ↦ if j.1=l then 1 else 0

noncomputable def design (m : L → ℕ) (rep : ℕ) : Matrix (Obs m rep) ((r : L) × Fin (m r)) ℝ :=
  fun i j ↦ incidence (groups m rep) j.1 i j.2

/-- The native design applies the original additive group intercepts. -/
theorem design_mulVec (m : L → ℕ) (rep : ℕ) (a : ((r : L) × Fin (m r)) → ℝ) (i : Obs m rep) :
    (design m rep *ᵥ a) i=∑ r, a ⟨r,i.1 r⟩ := by
  simp only [design,Matrix.mulVec,dotProduct,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  change (∑ k, (if i.1 r=k then (1 : ℝ) else 0)*a ⟨r,k⟩)=a ⟨r,i.1 r⟩
  rw [Finset.sum_eq_single (i.1 r)]
  · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · simp

/-- Equal original group counts give the native incidence Gram matrix. -/
theorem incidence_gram (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (r : L) :
    (incidence (groups m rep) r).transpose*incidence (groups m rep) r=
      groupSize m rep r • (1 : Matrix (Fin (m r)) (Fin (m r)) ℝ) := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,incidence,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hab : a=b
  · subst b
    have he i : (if groups m rep r i=a then (1 : ℝ) else 0)*(if groups m rep r i=a then 1 else 0)=(if groups m rep r i=a then 1 else 0) := by split_ifs <;> norm_num
    simp only [ite_true,mul_one]
    rw [Finset.sum_congr rfl (fun i _ ↦ he i)]
    exact group_count m hm rep r a
  · have hz i : (if groups m rep r i=a then (1 : ℝ) else 0)*(if groups m rep r i=b then 1 else 0)=0 := by
      by_cases hia : groups m rep r i=a
      · simp [hia,hab]
      · simp [hia]
    simp only [hz,Finset.sum_const_zero,ite_eq_right hab,mul_zero]

/-- Original group averaging fixes the native incidence columns. -/
theorem average_fixes_incidence (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep) (r : L) :
    average (groups m rep) (groupSize m rep) r*incidence (groups m rep) r=incidence (groups m rep) r := by
  have he := ScaledGramProjection.projection _ _ (group_size_positive m hm rep hrep r) (incidence_gram m hm rep r)
  have ha : average (groups m rep) (groupSize m rep) r=fixedProjection (incidence (groups m rep) r) :=
    (average_incidence _ _ r).trans he.symm
  rw [ha,fixed_design]

/-- The native complement annihilates each original group column. -/
theorem complement_incidence (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep) (r : L) :
    complement (groups m rep) (groupSize m rep)*incidence (groups m rep) r=0 := by
  letI : Nonempty (Obs m rep) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,hrep⟩)⟩
  have hc := complement_average (groups m rep) (groupSize m rep) Fintype.card_pos
    (fun j ↦ (group_size_positive m hm rep hrep j).ne') (group_count m hm rep)
    (fun j k hjk ↦ pair_count m hm rep hrep j k hjk) r
  have hcs : (complement (groups m rep) (groupSize m rep)).transpose=complement (groups m rep) (groupSize m rep) :=
    (block_properties m hm rep hrep).1 (Sum.inr (Sum.inr ()))
  have hcr := congrArg Matrix.transpose hc
  simp only [Matrix.transpose_mul,average_symmetric,hcs,Matrix.transpose_zero] at hcr
  calc
    _ = complement (groups m rep) (groupSize m rep)*(average (groups m rep) (groupSize m rep) r*incidence (groups m rep) r) := by
      rw [average_fixes_incidence m hm rep hrep r]
    _ = _ := by rw [← Matrix.mul_assoc,hcr,Matrix.zero_mul]

/-- The native stacked random design has exactly the usual ANOVA residual
projector; this identifies the original column space, without padding. -/
theorem residual (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep) (l : L) :
    residualMatrix (design m rep)=complement (groups m rep) (groupSize m rep) := by
  symm
  apply residual_unique
  · exact (block_properties m hm rep hrep).1 (Sum.inr (Sum.inr ()))
  · ext i j
    exact congrArg (fun M ↦ M i j.2) (complement_incidence m hm rep hrep j.1)
  · intro y
    let c : ℝ := (Fintype.card (Obs m rep) : ℝ)⁻¹*∑ i, y i
    let a : ((r : L) × Fin (m r)) → ℝ := fun j ↦
      (groupSize m rep j.1)⁻¹*((incidence (groups m rep) j.1).transpose *ᵥ y) j.2-c+(if j.1=l then c else 0)
    refine ⟨a,?_⟩
    have hc : (constant : Matrix (Obs m rep) (Obs m rep) ℝ) *ᵥ y=fun _ ↦ c := by
      ext i
      simp only [constant,Matrix.mulVec,dotProduct,← Finset.mul_sum,c]
    have havg r i : (average (groups m rep) (groupSize m rep) r *ᵥ y) i=
        (groupSize m rep r)⁻¹*((incidence (groups m rep) r).transpose *ᵥ y) (i.1 r) := by
      simp only [average_incidence,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Pi.smul_apply,smul_eq_mul]
      congr 1
      change (∑ k, (if i.1 r=k then (1 : ℝ) else 0)*((incidence (groups m rep) r).transpose *ᵥ y) k)=_
      rw [Finset.sum_eq_single (i.1 r)]
      · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · simp
    ext i
    rw [design_mulVec]
    simp only [a,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [complement,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.sum_mulVec,Pi.sub_apply,Finset.sum_apply,
      centered,Matrix.sub_mulVec,Pi.sub_apply,hc,havg,Finset.sum_sub_distrib]
    ring

/-- The native random-intercept columns already contain the fixed intercept. -/
theorem intercept_represented (m : L → ℕ) (rep : ℕ) (l : L) :
    design m rep*interceptCoefficients m l=BalancedFixedSpace.intercept := by
  ext i j
  change (design m rep *ᵥ (fun j ↦ if j.1=l then (1 : ℝ) else 0)) i=1
  rw [design_mulVec]
  simp

/-- The native random-design residual removes the fixed intercept. -/
theorem intercept_annihilated (m : L → ℕ) (rep : ℕ) (l : L) :
    residualMatrix (design m rep)*(BalancedFixedSpace.intercept : Matrix (Obs m rep) Unit ℝ)=0 := by
  rw [← intercept_represented m rep l,← Matrix.mul_assoc,residual_matrix_annihilates,Matrix.zero_mul]

/-- Appending a literal zero fixed column does not alter a column space. -/
theorem zero_column_residual {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    (X : Matrix I F ℝ) : residualMatrix (Matrix.fromCols (0 : Matrix I Unit ℝ) X)=residualMatrix X := by
  symm
  apply residual_unique
  · exact residual_matrix_symmetric X
  · rw [Matrix.mul_fromCols,Matrix.mul_zero,residual_matrix_annihilates,Matrix.fromCols_zero]
  · intro y
    obtain ⟨a,ha⟩ := residual_decomposition X y
    refine ⟨Sum.elim (fun _ ↦ 0) a,?_⟩
    simpa only [Matrix.fromCols_mulVec,Matrix.zero_mulVec,zero_add,Function.comp_def,Sum.elim_inr] using ha

/-- The random-design projection retains only the original within profile
from the full fixed design [1,x]. -/
theorem projected_fixed (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) :
    residualMatrix (design m rep)*BalancedFixedSpace.design (RepeatedProfileDesign.within m rep x)=
      Matrix.fromCols (0 : Matrix (Obs m rep) Unit ℝ) (RepeatedProfileDesign.within m rep x) := by
  rw [BalancedFixedSpace.design,Matrix.mul_fromCols,intercept_annihilated m rep l,residual m hm rep hrep l]
  rw [(BalancedCrossedFixedSpectrum.within_space m hm rep hrep l _
    (fun r ↦ RepeatedProfileDesign.intercept_within m rep x hx r)).2]

/-- The combined original random and fixed design has exactly the R
projector used by the omitted-slope residual process. -/
theorem noise_projection (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) :
    ProjectedLikelihood.noiseProjection (design m rep) (BalancedFixedSpace.design (RepeatedProfileDesign.within m rep x))=
      OmittedSlopeGeometry.R m rep x := by
  rw [ProjectedLikelihood.noiseProjection,sequential_projection,projected_fixed m hm rep hrep x hx l,
    zero_column_residual,residual m hm rep hrep l,OmittedSlopeGeometry.R,fixedProjection]
  abel

/-- The original fixed-space invariance required by the O-mark identity
is an explicit native identity with H=diag(0,1). -/
theorem fixed_split (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (l : L) :
    residualMatrix (design m rep)*BalancedFixedSpace.design (RepeatedProfileDesign.within m rep x)=
      BalancedFixedSpace.design (RepeatedProfileDesign.within m rep x)*Matrix.diagonal
        (Sum.elim (fun _ : Unit ↦ (0 : ℝ)) (fun _ : Unit ↦ 1)) := by
  rw [projected_fixed m hm rep hrep x hx l]
  ext i j
  rcases j with j | j <;> simp [Matrix.mul_diagonal,BalancedFixedSpace.design,Matrix.fromCols]

/-- Both original primary O and fitted-Gaussian reference matrices equal
R for every nonnegative working component covariance. -/
theorem diagnostic_matrices (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (G : Matrix ((r : L) × Fin (m r)) ((r : L) × Fin (m r)) ℝ) (hG : G.PosSemidef) :
    DiagnosticDecomposition.diagnosticO (design m rep) (BalancedFixedSpace.design (RepeatedProfileDesign.within m rep x)) G=
      OmittedSlopeGeometry.R m rep x ∧
    DiagnosticCovariance.secondaryO (design m rep) (BalancedFixedSpace.design (RepeatedProfileDesign.within m rep x)) G=
      OmittedSlopeGeometry.R m rep x := by
  have hX := OmittedSlopeGeometry.design_injective m hm rep hrep x hx hx2 l
  have hsplit := fixed_split m hm rep hrep x hx l
  constructor
  · rw [OrthogonalFixedSplit.invariant_O_identity _ _ G hG hX _ hsplit,noise_projection m hm rep hrep x hx l]
  · rw [OrthogonalFixedSplit.invariant_O_reference _ _ G hG hX _ hsplit,noise_projection m hm rep hrep x hx l]
end BalancedStackedIncidence
end ResidualProcesses

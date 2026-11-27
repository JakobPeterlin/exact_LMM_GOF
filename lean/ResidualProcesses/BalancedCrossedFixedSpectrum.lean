import ResidualProcesses.BalancedCrossedSpectrum
import ResidualProcesses.BalancedFixedSpace

/-! Original fixed-effect and error eigenspaces for balanced crossed
random intercepts. The within-group fixed columns split the actual noise
complement; no fitted-space or eigenspace identity is an assumption. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedCrossedFixedSpectrum

open BalancedCrossedCounts BalancedIncidenceProjection ProjectorFixedSplit

variable {L F : Type*} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

abbrev Block (L : Type*) := (Unit ⊕ Unit) ⊕ (L ⊕ Unit)
noncomputable def blocks (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ) :
    Block L → Matrix (Obs m rep) (Obs m rep) ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ constant) (fun _ ↦ fixedProjection X))
    (Sum.elim (centered (BalancedCrossedSpectrum.groups m rep) (groupSize m rep))
      (fun _ ↦ complement (BalancedCrossedSpectrum.groups m rep) (groupSize m rep)-fixedProjection X))
noncomputable def eigenvalues (m : L → ℕ) (rep : ℕ) (t : ℝ) (u : L → ℝ) : Block L → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ t+∑ l, groupSize m rep l*u l) (fun _ ↦ t))
    (Sum.elim (fun l ↦ t+groupSize m rep l*u l) (fun _ ↦ t))

/-- The original group-orthogonality condition puts the actual within-fixed
columns in the noise complement and orthogonal to the intercept. -/
theorem within_space (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0) :
    (constant : Matrix (Obs m rep) (Obs m rep) ℝ)*X=0 ∧
      complement (BalancedCrossedSpectrum.groups m rep) (groupSize m rep)*X=X :=
  within_complement _ _ (fun l ↦ (group_size_positive m hm rep hrep l).ne')
    (group_count m hm rep) l₀ X hX

/-- Splitting off the actual fitted within-columns preserves completeness,
idempotence and pairwise orthogonality of all four kinds of block. -/
theorem block_properties (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0) :
    (∀ j, (blocks m rep X j).transpose=blocks m rep X j) ∧
    (∀ j, blocks m rep X j*blocks m rep X j=blocks m rep X j) ∧
    (∀ j k, j≠k → blocks m rep X j*blocks m rep X k=0) ∧
    (∑ j, blocks m rep X j)=1 := by
  obtain ⟨hs,hi,ho,hc⟩ := BalancedCrossedSpectrum.block_properties m hm rep hrep
  let R := complement (BalancedCrossedSpectrum.groups m rep) (groupSize m rep)
  have hRs : R.transpose=R := hs (Sum.inr (Sum.inr ()))
  have hRi : R*R=R := hi (Sum.inr (Sum.inr ()))
  have hRX : R*X=X := (within_space m hm rep hrep l₀ X hX).2
  have hr := remaining_projector R hRs hRi X hRX
  have hw := split_orthogonal R hRs X hRX
  have hzero : (constant : Matrix (Obs m rep) (Obs m rep) ℝ)*R=0 :=
    ho (Sum.inl ()) (Sum.inr (Sum.inr ())) (by simp)
  have hp := orthogonal_split R constant hRs X hRX hzero
  have hfactor l := orthogonal_split R (centered (BalancedCrossedSpectrum.groups m rep) (groupSize m rep) l)
    hRs X hRX (ho (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr ())) (by simp))
  have hsym : ∀ j, (blocks m rep X j).transpose=blocks m rep X j := by
    intro j
    rcases j with (⟨⟩ | ⟨⟩) | (j | ⟨⟩)
    · exact hs (Sum.inl ())
    · exact fixed_symmetric X
    · exact hs (Sum.inr (Sum.inl j))
    · exact hr.1
  have rev (A B : Matrix (Obs m rep) (Obs m rep) ℝ) (ha : A.transpose=A) (hb : B.transpose=B)
      (h : A*B=0) : B*A=0 := by
    simpa only [Matrix.transpose_mul,ha,hb,Matrix.transpose_zero] using congrArg Matrix.transpose h
  refine ⟨hsym,?_,?_,?_⟩
  · intro j
    rcases j with (⟨⟩ | ⟨⟩) | (j | ⟨⟩)
    · exact hi (Sum.inl ())
    · exact fixed_idempotent X
    · exact hi (Sum.inr (Sum.inl j))
    · exact hr.2
  · intro j k hjk
    rcases j with (⟨⟩ | ⟨⟩) | (j | ⟨⟩) <;> rcases k with (⟨⟩ | ⟨⟩) | (k | ⟨⟩)
    · exact False.elim (hjk rfl)
    · exact hp.1
    · exact ho (Sum.inl ()) (Sum.inr (Sum.inl k)) (by simp)
    · exact hp.2
    · exact rev _ _ constant_symmetric (fixed_symmetric X) hp.1
    · exact False.elim (hjk rfl)
    · exact rev _ _ (hs (Sum.inr (Sum.inl k))) (fixed_symmetric X) (hfactor k).1
    · exact hw.1
    · exact ho (Sum.inr (Sum.inl j)) (Sum.inl ()) (by simp)
    · exact (hfactor j).1
    · exact ho (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl k)) (by intro h; cases h; exact hjk rfl)
    · exact (hfactor j).2
    · exact rev _ _ constant_symmetric hr.1 hp.2
    · exact hw.2
    · exact rev _ _ (hs (Sum.inr (Sum.inl k))) hr.1 (hfactor k).2
    · exact False.elim (hjk rfl)
  · simp only [blocks,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,complement]
    abel

/-- The original covariance has the stated eigenvalue on both fitted and
remaining noise pieces. -/
theorem covariance_actions (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (t : ℝ) (u : L → ℝ) (j : Block L) :
    covariance (BalancedCrossedSpectrum.groups m rep) t u*blocks m rep X j=
      eigenvalues m rep t u j • blocks m rep X j := by
  have hs := (BalancedCrossedSpectrum.block_properties m hm rep hrep).1 (Sum.inr (Sum.inr ()))
  have hRX := (within_space m hm rep hrep l₀ X hX).2
  have hc := BalancedCrossedSpectrum.covariance_actions m hm rep hrep t u
  have hh := covariance_split _ hs X hRX _ t (hc (Sum.inr (Sum.inr ())))
  rcases j with (⟨⟩ | ⟨⟩) | (j | ⟨⟩)
  · exact hc (Sum.inl ())
  · exact hh.1
  · exact hc (Sum.inr (Sum.inl j))
  · exact hh.2

/-- The fitted blocks sum to the projector of the actual unnormalised
intercept and original within-fixed columns. -/
theorem actual_fitted_projection (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0) :
    (∑ j : Unit ⊕ Unit, blocks m rep X (Sum.inl j))=fixedProjection (BalancedFixedSpace.design X) := by
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  rw [BalancedFixedSpace.design_projection Fintype.card_pos X (within_space m hm rep hrep l₀ X hX).1]
  simp only [blocks,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]


/-- Full rank of the original fixed design entails full rank of its actual
within columns, without an independent rank premise. -/
theorem within_injective (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ)
    (hX : Function.Injective (BalancedFixedSpace.design X).mulVec) : Function.Injective X.mulVec := by
  intro a b h
  have hh : (BalancedFixedSpace.design X) *ᵥ (Sum.elim (fun _ : Unit ↦ 0) a)=
      (BalancedFixedSpace.design X) *ᵥ (Sum.elim (fun _ : Unit ↦ 0) b) := by
    simp only [BalancedFixedSpace.design,Matrix.fromCols_mulVec_sumElim]
    rw [h]
  have he := hX hh
  funext j
  exact congrFun he (Sum.inr j)

/-- The original intercept has precisely one fitted eigen-coordinate. -/
theorem constant_dimension (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (X : Matrix (Obs m rep) F ℝ) :
    OrthogonalBlockBasis.dimension (blocks m rep X (Sum.inl (Sum.inl ())))=1 :=
  BalancedCrossedSpectrum.constant_dimension m hm rep hrep

/-- The fitted within block has the original within-column count. -/
theorem within_dimension (m : L → ℕ) (rep : ℕ) (X : Matrix (Obs m rep) F ℝ)
    (hX : Function.Injective (BalancedFixedSpace.design X).mulVec) :
    OrthogonalBlockBasis.dimension (blocks m rep X (Sum.inl (Sum.inr ())))=Fintype.card F := by
  change OrthogonalBlockBasis.dimension (fixedProjection X)=Fintype.card F
  rw [OrthogonalBlockBasis.dimension_rank _ (fixed_symmetric X) (fixed_idempotent X),
    fixed_rank X (within_injective m rep X hX)]

/-- The original centred factor degrees remain m_l-1 after fitting X_W. -/
theorem factor_dimension (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (X : Matrix (Obs m rep) F ℝ) (l : L) :
    OrthogonalBlockBasis.dimension (blocks m rep X (Sum.inr (Sum.inl l)))=m l-1 :=
  BalancedCrossedSpectrum.factor_dimension m hm rep hrep l

/-- Remaining error degrees are n-1-p_W-sum_l(m_l-1), derived on the
original crossed observation space and with the actual fixed design. -/
theorem error_dimension (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec) :
    OrthogonalBlockBasis.dimension (blocks m rep X (Sum.inr (Sum.inr ())))+
      Fintype.card F+1+∑ l, (m l-1)=Fintype.card (Obs m rep) := by
  let R := complement (BalancedCrossedSpectrum.groups m rep) (groupSize m rep)
  obtain ⟨hs,hi,_,_⟩ := BalancedCrossedSpectrum.block_properties m hm rep hrep
  have hRs : R.transpose=R := hs (Sum.inr (Sum.inr ()))
  have hRi : R*R=R := hi (Sum.inr (Sum.inr ()))
  have hRX := (within_space m hm rep hrep l₀ X hX).2
  have hp := remaining_projector R hRs hRi X hRX
  have hr := remaining_rank R hRs hRi X hRX (within_injective m rep X hXi)
  have hd := BalancedCrossedSpectrum.complement_dimension m hm rep hrep
  change OrthogonalBlockBasis.dimension (R-fixedProjection X)+Fintype.card F+1+∑ l, (m l-1)=_
  rw [OrthogonalBlockBasis.dimension_rank _ hp.1 hp.2,hr]
  change OrthogonalBlockBasis.dimension R+1+∑ l, (m l-1)=_ at hd
  rwa [OrthogonalBlockBasis.dimension_rank R hRs hRi] at hd

end BalancedCrossedFixedSpectrum
end ResidualProcesses

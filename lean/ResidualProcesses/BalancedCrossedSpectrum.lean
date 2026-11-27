import ResidualProcesses.BalancedIncidenceProjection
import ResidualProcesses.BalancedCrossedCounts
import ResidualProcesses.OrthogonalBlockBasis

/-! Complete original-observation eigenspace coordinates for a replicated
complete crossed random-intercept design. The count, projection, dimension
and orthonormal-basis properties are all derived from the original layout. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedCrossedSpectrum

open BalancedCrossedCounts BalancedIncidenceProjection

variable {L : Type*} [Fintype L] [DecidableEq L]
abbrev Block (L : Type*) := Unit ⊕ (L ⊕ Unit)
noncomputable def groups (m : L → ℕ) (rep : ℕ) (l : L) (i : Obs m rep) : Fin (m l) := i.1 l
noncomputable def blocks (m : L → ℕ) (rep : ℕ) : Block L → Matrix (Obs m rep) (Obs m rep) ℝ :=
  Sum.elim (fun _ ↦ constant) (Sum.elim (centered (groups m rep) (groupSize m rep))
    (fun _ ↦ complement (groups m rep) (groupSize m rep)))
noncomputable def eigenvalues (m : L → ℕ) (rep : ℕ) (t : ℝ) (u : L → ℝ) : Block L → ℝ :=
  Sum.elim (fun _ ↦ t+∑ l, groupSize m rep l*u l)
    (Sum.elim (fun l ↦ t+groupSize m rep l*u l) (fun _ ↦ t))

/-- The complete layout supplies every balance premise and all actual
constant/factor/complement projector properties. -/
theorem block_properties (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep) :
    (∀ j, (blocks m rep j).transpose=blocks m rep j) ∧
    (∀ j, blocks m rep j*blocks m rep j=blocks m rep j) ∧
    (∀ j k, j≠k → blocks m rep j*blocks m rep k=0) ∧
    (∑ j, blocks m rep j)=1 := by
  let g := groups m rep
  let k := groupSize m rep
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  have hn : 0 < Fintype.card (Obs m rep) := Fintype.card_pos
  have hk l : k l ≠ 0 := (group_size_positive m hm rep hrep l).ne'
  have hcount l a : (∑ i : Obs m rep, if g l i=a then (1 : ℝ) else 0)=k l := group_count m hm rep l a
  have hcross l r (hlr : l≠r) a b : (∑ i : Obs m rep, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=
      k l*k r/(Fintype.card (Obs m rep) : ℝ) := pair_count m hm rep hrep l r hlr a b
  have hc := complement_projector g k hn hk hcount hcross
  have hct : (constant : Matrix (Obs m rep) (Obs m rep) ℝ)*complement g k=0 := by
    simpa only [Matrix.transpose_mul,constant_symmetric,hc.1,Matrix.transpose_zero] using
      congrArg Matrix.transpose (complement_constant g k hn hk hcount)
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    rcases j with ⟨⟩ | j | ⟨⟩
    · exact constant_symmetric
    · exact (centered_idempotent g k j hn (hk j) (hcount j)).1
    · exact hc.1
  · intro j
    rcases j with ⟨⟩ | j | ⟨⟩
    · exact constant_idempotent hn
    · exact (centered_idempotent g k j hn (hk j) (hcount j)).2
    · exact hc.2
  · intro j v hjv
    rcases j with ⟨⟩ | j | ⟨⟩ <;> rcases v with ⟨⟩ | v | ⟨⟩
    · exact False.elim (hjv rfl)
    · exact (constant_centered g k v hn (hk v) (hcount v)).1
    · exact hct
    · exact (constant_centered g k j hn (hk j) (hcount j)).2
    · have hne : j≠v := fun h ↦ hjv (by rw [h])
      exact centered_cross g k j v hn (hk j) (hk v) (hcount j) (hcount v) (hcross j v hne)
    · exact (centered_complement g k hn hk hcount hcross j).1
    · exact complement_constant g k hn hk hcount
    · exact (centered_complement g k hn hk hcount hcross v).2
    · exact False.elim (hjv rfl)
  · simp only [blocks,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,complement]
    abel

/-- Actual observation covariance has the stated action on every constructed
projector, for arbitrary feasible or infeasible numeric variance values. -/
theorem covariance_actions (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (t : ℝ) (u : L → ℝ) (j : Block L) :
    covariance (groups m rep) t u*blocks m rep j=eigenvalues m rep t u j • blocks m rep j := by
  let g := groups m rep
  let k := groupSize m rep
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  have hn : 0 < Fintype.card (Obs m rep) := Fintype.card_pos
  have hk l : k l ≠ 0 := (group_size_positive m hm rep hrep l).ne'
  have hcount l a : (∑ i : Obs m rep, if g l i=a then (1 : ℝ) else 0)=k l := group_count m hm rep l a
  have hcross l r (hlr : l≠r) a b : (∑ i : Obs m rep, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=
      k l*k r/(Fintype.card (Obs m rep) : ℝ) := pair_count m hm rep hrep l r hlr a b
  rcases j with ⟨⟩ | j | ⟨⟩
  · exact covariance_constant g k hk hcount t u
  · exact covariance_centered g k hk hcount hcross t u j
  · exact covariance_complement g k hn hk hcount hcross t u

noncomputable def coordinates (m : L → ℕ) (rep : ℕ) := OrthogonalBlockBasis.assembled (blocks m rep)

/-- The complete eigenbasis and the original covariance diagonalization are
constructed from complete crossing, not supplied as a premise. -/
theorem actual_diagonalization (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (t : ℝ) (u : L → ℝ) :
    (coordinates m rep).transpose*coordinates m rep=1 ∧
    coordinates m rep*(coordinates m rep).transpose=1 ∧
    covariance (groups m rep) t u=coordinates m rep*
      Matrix.diagonal (fun a : (j : Block L) × Fin (OrthogonalBlockBasis.dimension (blocks m rep j)) ↦ eigenvalues m rep t u a.1)*
      (coordinates m rep).transpose := by
  obtain ⟨hs,hi,ho,hc⟩ := block_properties m hm rep hrep
  exact ⟨OrthogonalBlockBasis.assembled_orthonormal _ hs hi ho,
    OrthogonalBlockBasis.assembled_spans _ hs hi hc,
    OrthogonalBlockBasis.covariance_diagonalization _ hs hi hc _ _ (covariance_actions m hm rep hrep t u)⟩

/-- All members of the actual covariance family commute, including boundaries. -/
theorem actual_commutation (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (t v : ℝ) (u w : L → ℝ) :
    covariance (groups m rep) t u*covariance (groups m rep) v w=
      covariance (groups m rep) v w*covariance (groups m rep) t u :=
  covariances_commute (groups m rep) (groupSize m rep) (fun l ↦ (group_size_positive m hm rep hrep l).ne')
    (fun l r h a b ↦ pair_count m hm rep hrep l r h a b) t v u w

/-- The constant coordinate block contains precisely one column. -/
theorem constant_dimension (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep) :
    OrthogonalBlockBasis.dimension (blocks m rep (Sum.inl ()))=1 := by
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  have hn : 0 < Fintype.card (Obs m rep) := Fintype.card_pos
  change OrthogonalBlockBasis.dimension (constant : Matrix (Obs m rep) (Obs m rep) ℝ)=1
  rw [OrthogonalBlockBasis.dimension_rank _ constant_symmetric (constant_idempotent hn),constant_rank hn]

/-- Each original centred factor has exactly m_l-1 orthonormal coordinates. -/
theorem factor_dimension (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep) (l : L) :
    OrthogonalBlockBasis.dimension (blocks m rep (Sum.inr (Sum.inl l)))=m l-1 := by
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  have hn : 0 < Fintype.card (Obs m rep) := Fintype.card_pos
  have hk := (group_size_positive m hm rep hrep l).ne'
  have hp := centered_idempotent (groups m rep) (groupSize m rep) l hn hk (group_count m hm rep l)
  change OrthogonalBlockBasis.dimension (centered (groups m rep) (groupSize m rep) l)=m l-1
  rw [OrthogonalBlockBasis.dimension_rank _ hp.1 hp.2]
  have hh := centered_rank (groups m rep) (groupSize m rep) l hn hk (group_count m hm rep l)
  have he : ((m l-1 : ℕ) : ℝ)=(m l : ℝ)-1 := by rw [Nat.cast_sub (Nat.succ_le_of_lt (hm l)),Nat.cast_one]
  rw [← he] at hh
  exact_mod_cast hh

/-- All remaining original observations belong to the orthogonal complement;
its dimension is derived rather than independently specified. -/
theorem complement_dimension (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep) :
    OrthogonalBlockBasis.dimension (blocks m rep (Sum.inr (Sum.inr ())))+1+
      ∑ l, (m l-1)=Fintype.card (Obs m rep) := by
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  have hn : 0 < Fintype.card (Obs m rep) := Fintype.card_pos
  have hk l := (group_size_positive m hm rep hrep l).ne'
  have hcount := group_count m hm rep
  have hcross := pair_count m hm rep hrep
  have hp := complement_projector (groups m rep) (groupSize m rep) hn hk hcount hcross
  have hh := complement_rank (groups m rep) (groupSize m rep) hn hk hcount hcross
  change OrthogonalBlockBasis.dimension (complement (groups m rep) (groupSize m rep))+1+
    ∑ l, (m l-1)=Fintype.card (Obs m rep)
  rw [OrthogonalBlockBasis.dimension_rank _ hp.1 hp.2]
  have hs : ((∑ l, (m l-1) : ℕ) : ℝ)=∑ l, ((m l : ℝ)-1) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Nat.cast_sub (Nat.succ_le_of_lt (hm l)),Nat.cast_one]
  have he : (((complement (groups m rep) (groupSize m rep)).rank+1+∑ l, (m l-1) : ℕ) : ℝ)=
      (Fintype.card (Obs m rep) : ℝ) := by
    simp only [Nat.cast_add,Nat.cast_one,hs]
    linarith
  exact_mod_cast he

end BalancedCrossedSpectrum
end ResidualProcesses

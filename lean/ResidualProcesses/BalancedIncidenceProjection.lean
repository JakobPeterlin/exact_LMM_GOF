import ResidualProcesses.PredictionMatrices
import ResidualProcesses.ProjectionGeometry

/-! Actual incidence projectors for balanced crossed intercepts. The only
balance premises are group and pairwise intersection counts on the original
observation indices. Covariance eigenspaces and their orthogonality are derived. -/

open Matrix Finset
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedIncidenceProjection

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    {m : L → ℕ}

noncomputable def incidence (g : (l : L) → I → Fin (m l)) (l : L) : Matrix I (Fin (m l)) ℝ :=
  fun i a ↦ if g l i=a then 1 else 0
noncomputable def constant : Matrix I I ℝ := fun _ _ ↦ (Fintype.card I : ℝ)⁻¹
noncomputable def average (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L) : Matrix I I ℝ :=
  fun i j ↦ if g l i=g l j then (k l)⁻¹ else 0
noncomputable def centered (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L) : Matrix I I ℝ :=
  average g k l-(constant : Matrix I I ℝ)

/-- The group-mean operator is the scaled actual incidence cross-product. -/
theorem average_incidence (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L) :
    average g k l=(k l)⁻¹ • (incidence g l*(incidence g l).transpose) := by
  ext i j
  simp only [average,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,incidence]
  by_cases he : g l i=g l j
  · simp [he]
  · simp [he,ite_mul,Finset.sum_ite_eq',Finset.mem_univ]

theorem average_symmetric (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L) :
    (average g k l).transpose=average g k l := by
  ext i j
  simp only [average,Matrix.transpose_apply,eq_comm]

theorem constant_symmetric : (constant : Matrix I I ℝ).transpose=constant := rfl

/-- The constant mean is an actual orthogonal projection for a nonempty design. -/
theorem constant_idempotent (hn : 0 < Fintype.card I) :
    (constant : Matrix I I ℝ)*constant=constant := by
  ext i j
  simp only [Matrix.mul_apply,constant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn' : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Uniform group counts supply the exact unit row sums. -/
theorem average_row_sum (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L)
    (hk : k l ≠ 0) (hcount : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) (i : I) :
    (∑ j, average g k l i j)=1 := by
  have hh := hcount (g l i)
  have he : (∑ j, average g k l i j)=(k l)⁻¹*∑ j, if g l j=g l i then (1 : ℝ) else 0 := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [average,eq_comm]
  rw [he,hh,inv_mul_cancel₀ hk]

/-- Every group-mean projection fixes the constant subspace. -/
theorem average_constant (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L)
    (hk : k l ≠ 0) (hcount : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) :
    average g k l*(constant : Matrix I I ℝ)=constant := by
  ext i j
  simp only [Matrix.mul_apply,constant,← Finset.sum_mul,average_row_sum g k l hk hcount,one_mul]

theorem constant_average (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L)
    (hk : k l ≠ 0) (hcount : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) :
    (constant : Matrix I I ℝ)*average g k l=constant := by
  simpa only [Matrix.transpose_mul,average_symmetric,constant_symmetric] using
    congrArg Matrix.transpose (average_constant g k l hk hcount)

/-- Uniform group counts make the actual averaging matrix idempotent. -/
theorem average_idempotent (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L)
    (hk : k l ≠ 0) (hcount : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) :
    average g k l*average g k l=average g k l := by
  ext i j
  by_cases he : g l i=g l j
  · have hterm (a : I) : average g k l i a*average g k l a j=
        average g k l i a*(k l)⁻¹ := by
      by_cases hia : g l i=g l a
      · have haj : g l a=g l j := hia.symm.trans he
        simp only [average,if_pos hia,if_pos haj]
      · simp only [average,if_neg hia,zero_mul]
    simp only [Matrix.mul_apply,hterm,← Finset.sum_mul,average_row_sum g k l hk hcount]
    simp [average,he]
  · rw [Matrix.mul_apply]
    have hz : ∀ a, average g k l i a*average g k l a j=0 := by
      intro a
      by_cases hia : g l i=g l a
      · have haj : g l a≠g l j := fun h ↦ he (hia.trans h)
        simp [average,hia,haj]
      · simp [average,hia]
    calc
      _ = ∑ _a : I, (0 : ℝ) := Finset.sum_congr rfl (fun a _ ↦ hz a)
      _ = _ := by simp [average,he]

/-- Balanced pairwise group intersections yield the constant projection as
the product of two distinct actual factor-mean projections. -/
theorem average_cross (g : (l : L) → I → Fin (m l)) (k : L → ℝ)
    (l r : L) (hk : k l ≠ 0) (hr : k r ≠ 0)
    (hcross : ∀ a b, (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=
      k l*k r/(Fintype.card I : ℝ)) :
    average g k l*average g k r=(constant : Matrix I I ℝ) := by
  ext i j
  have hterm (a : I) : average g k l i a*average g k r a j=
      ((k l)⁻¹*(k r)⁻¹)*(if g l a=g l i ∧ g r a=g r j then (1 : ℝ) else 0) := by
    simp only [average]
    split_ifs <;> simp_all [eq_comm]
  simp only [Matrix.mul_apply,hterm,← Finset.mul_sum,hcross,constant]
  field_simp

/-- The centred level projector is genuinely orthogonal and idempotent. -/
theorem centered_idempotent (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L)
    (hn : 0 < Fintype.card I) (hk : k l ≠ 0)
    (hcount : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) :
    (centered g k l).transpose=centered g k l ∧ centered g k l*centered g k l=centered g k l := by
  constructor
  · simp only [centered,Matrix.transpose_sub,average_symmetric,constant_symmetric]
  · simp only [centered,Matrix.sub_mul,Matrix.mul_sub,average_idempotent g k l hk hcount,
      average_constant g k l hk hcount,constant_average g k l hk hcount,constant_idempotent hn,sub_self,sub_zero]

/-- Distinct centred factor spaces are orthogonal, directly from their
original group-intersection counts. -/
theorem centered_cross (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l r : L)
    (hn : 0 < Fintype.card I) (hk : k l ≠ 0) (hr : k r ≠ 0)
    (hcountl : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (hcountr : ∀ a, (∑ i : I, if g r i=a then (1 : ℝ) else 0)=k r)
    (hcross : ∀ a b, (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=
      k l*k r/(Fintype.card I : ℝ)) : centered g k l*centered g k r=0 := by
  simp only [centered,Matrix.sub_mul,Matrix.mul_sub,average_cross g k l r hk hr hcross,
    average_constant g k l hk hcountl,constant_average g k r hr hcountr,constant_idempotent hn,sub_self]

/-- Total observation count follows from the original balanced group counts. -/
theorem total_count (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L)
    (hcount : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) :
    (Fintype.card I : ℝ)=(m l : ℝ)*k l := by
  calc
    _ = ∑ i : I, ∑ a : Fin (m l), if g l i=a then (1 : ℝ) else 0 := by simp
    _ = ∑ a : Fin (m l), ∑ i : I, if g l i=a then (1 : ℝ) else 0 := Finset.sum_comm
    _ = _ := by simp only [hcount,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The centred factor eigenspace has its actual m_l-1 degrees of freedom. -/
theorem centered_rank (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L)
    (hn : 0 < Fintype.card I) (hk : k l ≠ 0)
    (hcount : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) :
    ((centered g k l).rank : ℝ)=(m l : ℝ)-1 := by
  rw [← PredictionMatrices.projection_trace_rank _ (centered_idempotent g k l hn hk hcount).2]
  have hn' : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Matrix.trace,Matrix.diag,centered,Matrix.sub_apply,average,ite_true,constant,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_inv_cancel₀ hn',total_count g k l hcount]
  field_simp

/-- Constants are orthogonal to every centred factor eigenspace. -/
theorem constant_centered (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (l : L)
    (hn : 0 < Fintype.card I) (hk : k l ≠ 0)
    (hcount : ∀ a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) :
    (constant : Matrix I I ℝ)*centered g k l=0 ∧ centered g k l*(constant : Matrix I I ℝ)=0 := by
  simp only [centered,Matrix.mul_sub,Matrix.sub_mul,constant_average g k l hk hcount,
    average_constant g k l hk hcount,constant_idempotent hn,sub_self,and_self]

noncomputable def covariance (g : (l : L) → I → Fin (m l)) (t : ℝ) (u : L → ℝ) : Matrix I I ℝ :=
  t • 1+∑ l, u l • (incidence g l*(incidence g l).transpose)

/-- Observation covariance is exactly a combination of actual group-mean
projectors, with the proper group-size eigenvalue increments. -/
theorem covariance_averages (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (hk : ∀ l, k l ≠ 0)
    (t : ℝ) (u : L → ℝ) :
    covariance g t u=t • 1+∑ l, (k l*u l) • average g k l := by
  unfold covariance
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [average_incidence,smul_smul]
  congr 1
  field_simp [hk l]

/-- Every pair of the actual factor-mean operators commutes. -/
theorem averages_commute (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (hk : ∀ l, k l ≠ 0)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ))
    (l r : L) : average g k l*average g k r=average g k r*average g k l := by
  by_cases hlr : l=r
  · rw [hlr]
  · rw [average_cross g k l r (hk l) (hk r) (hcross l r hlr),
      average_cross g k r l (hk r) (hk l) (hcross r l (Ne.symm hlr))]

/-- Actual balanced incidence covariance matrices commute for all variance
parameters, including zero and boundary components. -/
theorem covariances_commute (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (hk : ∀ l, k l ≠ 0)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ))
    (t v : ℝ) (u w : L → ℝ) : covariance g t u*covariance g v w=covariance g v w*covariance g t u := by
  rw [covariance_averages g k hk,covariance_averages g k hk]
  let A := ∑ l, (k l*u l) • average g k l
  let B := ∑ l, (k l*w l) • average g k l
  have hs : A*B=B*A := by
    dsimp only [A,B]
    simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_sum,Matrix.mul_smul,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro l hl
    rw [averages_commute g k hk hcross l r]
    congr 1
    ring
  change (t • (1 : Matrix I I ℝ)+A)*(v • 1+B)=(v • 1+B)*(t • 1+A)
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_add,smul_smul,hs]
  rw [mul_comm t v]
  abel

/-- An averaging operator acts as identity on its own centred factor space
and as zero on each other factor space. -/
theorem average_centered (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ))
    (l r : L) : average g k l*centered g k r=if l=r then centered g k r else 0 := by
  by_cases hlr : l=r
  · subst r
    simp only [centered,Matrix.mul_sub,average_idempotent g k l (hk l) (hcount l),
      average_constant g k l (hk l) (hcount l),ite_true]
  · simp only [centered,Matrix.mul_sub,average_cross g k l r (hk l) (hk r) (hcross l r hlr),
      average_constant g k l (hk l) (hcount l),if_neg hlr,sub_self]

/-- The actual constant-space covariance eigenvalue includes every factor. -/
theorem covariance_constant (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (t : ℝ) (u : L → ℝ) :
    covariance g t u*(constant : Matrix I I ℝ)=(t+∑ l, k l*u l) • constant := by
  rw [covariance_averages g k hk]
  simp only [Matrix.add_mul,Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,
    average_constant g k _ (hk _) (hcount _),add_smul,Finset.sum_smul]

/-- Actual centred-factor covariance eigenvalues remain t+k_l u_l at a
zero component; this identity makes no interior-parameter assumption. -/
theorem covariance_centered (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ))
    (t : ℝ) (u : L → ℝ) (l : L) : covariance g t u*centered g k l=(t+k l*u l) • centered g k l := by
  rw [covariance_averages g k hk]
  simp only [Matrix.add_mul,Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,
    average_centered g k hk hcount hcross,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_smul]

noncomputable def complement (g : (l : L) → I → Fin (m l)) (k : L → ℝ) : Matrix I I ℝ :=
  1-constant-∑ l, centered g k l

/-- The complement removes the constant and all centred main-factor spaces. -/
theorem complement_constant (g : (l : L) → I → Fin (m l)) (k : L → ℝ)
    (hn : 0 < Fintype.card I) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l) :
    complement g k*(constant : Matrix I I ℝ)=0 := by
  simp only [complement,Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul,constant_idempotent hn,
    (constant_centered g k _ hn (hk _) (hcount _)).2,Finset.sum_const_zero,sub_self,sub_zero]

/-- The complement annihilates every original factor-mean projector. -/
theorem complement_average (g : (l : L) → I → Fin (m l)) (k : L → ℝ)
    (hn : 0 < Fintype.card I) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ))
    (l : L) : average g k l*complement g k=0 := by
  simp only [complement,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum,
    average_constant g k l (hk l) (hcount l),average_centered g k hk hcount hcross,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [centered,sub_self]

/-- The remaining covariance eigenvalue is exactly the noise variance. -/
theorem covariance_complement (g : (l : L) → I → Fin (m l)) (k : L → ℝ)
    (hn : 0 < Fintype.card I) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ))
    (t : ℝ) (u : L → ℝ) : covariance g t u*complement g k=t • complement g k := by
  rw [covariance_averages g k hk]
  simp only [Matrix.add_mul,Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,
    complement_average g k hn hk hcount hcross,smul_zero,Finset.sum_const_zero,add_zero]

/-- The explicit complement is a genuine orthogonal projector. -/
theorem complement_projector (g : (l : L) → I → Fin (m l)) (k : L → ℝ)
    (hn : 0 < Fintype.card I) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ)) :
    (complement g k).transpose=complement g k ∧ complement g k*complement g k=complement g k := by
  have hs : (complement g k).transpose=complement g k := by
    simp only [complement,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_sum,
      (centered_idempotent g k _ hn (hk _) (hcount _)).1,constant_symmetric]
  refine ⟨hs,?_⟩
  have hc : (constant : Matrix I I ℝ)*complement g k=0 := by
    simpa only [Matrix.transpose_mul,constant_symmetric,hs,Matrix.transpose_zero] using
      congrArg Matrix.transpose (complement_constant g k hn hk hcount)
  have he l : centered g k l*complement g k=0 := by
    simp only [centered,Matrix.sub_mul,complement_average g k hn hk hcount hcross,hc,sub_zero]
  conv_lhs => lhs; rw [complement]
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul,hc,he,Finset.sum_const_zero,sub_zero]

/-- The complement is orthogonal to each centred factor space on both sides. -/
theorem centered_complement (g : (l : L) → I → Fin (m l)) (k : L → ℝ)
    (hn : 0 < Fintype.card I) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ))
    (l : L) : centered g k l*complement g k=0 ∧ complement g k*centered g k l=0 := by
  have hs := (complement_projector g k hn hk hcount hcross).1
  have hc : (constant : Matrix I I ℝ)*complement g k=0 := by
    simpa only [Matrix.transpose_mul,constant_symmetric,hs,Matrix.transpose_zero] using
      congrArg Matrix.transpose (complement_constant g k hn hk hcount)
  have he : centered g k l*complement g k=0 := by
    simp only [centered,Matrix.sub_mul,complement_average g k hn hk hcount hcross,hc,sub_zero]
  refine ⟨he,?_⟩
  simpa only [Matrix.transpose_mul,(centered_idempotent g k l hn (hk l) (hcount l)).1,hs,Matrix.transpose_zero] using
    congrArg Matrix.transpose he

/-- The constant eigenspace has one dimension. -/
theorem constant_rank (hn : 0 < Fintype.card I) : (constant : Matrix I I ℝ).rank=1 := by
  have hh := PredictionMatrices.projection_trace_rank (constant : Matrix I I ℝ) (constant_idempotent hn)
  have hn' : (Fintype.card I : ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : (constant : Matrix I I ℝ).trace=1 := by
    simp only [Matrix.trace,Matrix.diag,constant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn']
  rw [he] at hh
  exact_mod_cast hh.symm

/-- The complement dimension has the exact original ANOVA degrees of freedom. -/
theorem complement_rank (g : (l : L) → I → Fin (m l)) (k : L → ℝ)
    (hn : 0 < Fintype.card I) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (hcross : ∀ l r, l≠r → ∀ a b,
      (∑ i : I, if g l i=a ∧ g r i=b then (1 : ℝ) else 0)=k l*k r/(Fintype.card I : ℝ)) :
    ((complement g k).rank : ℝ)=(Fintype.card I : ℝ)-1-∑ l, ((m l : ℝ)-1) := by
  rw [← PredictionMatrices.projection_trace_rank _ (complement_projector g k hn hk hcount hcross).2]
  have hc : (constant : Matrix I I ℝ).trace=1 := by
    rw [PredictionMatrices.projection_trace_rank _ (constant_idempotent hn),constant_rank hn,Nat.cast_one]
  have he l : (centered g k l).trace=(m l : ℝ)-1 := by
    rw [PredictionMatrices.projection_trace_rank _ (centered_idempotent g k l hn (hk l) (hcount l)).2,
      centered_rank g k l hn (hk l) (hcount l)]
  simp only [complement,Matrix.trace_sub,Matrix.trace_sum,Matrix.trace_one,hc,he]

/-- Original within-group fixed columns are annihilated by every actual
factor average; the assertion follows directly from incidence orthogonality. -/
theorem within_average {F : Type*} [Fintype F] [DecidableEq F]
    (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (X : Matrix I F ℝ)
    (hX : ∀ l, (incidence g l).transpose*X=0) (l : L) : average g k l*X=0 := by
  rw [average_incidence,Matrix.smul_mul,Matrix.mul_assoc,hX,Matrix.mul_zero,smul_zero]

/-- The original orthogonality condition puts the additional fixed columns
inside the actual complement, including the constant-direction removal. -/
theorem within_complement {F : Type*} [Fintype F] [DecidableEq F]
    (g : (l : L) → I → Fin (m l)) (k : L → ℝ) (hk : ∀ l, k l ≠ 0)
    (hcount : ∀ l a, (∑ i : I, if g l i=a then (1 : ℝ) else 0)=k l)
    (l₀ : L) (X : Matrix I F ℝ) (hX : ∀ l, (incidence g l).transpose*X=0) :
    (constant : Matrix I I ℝ)*X=0 ∧ complement g k*X=X := by
  have hp : (constant : Matrix I I ℝ)*X=0 := by
    calc
      _ = ((constant : Matrix I I ℝ)*average g k l₀)*X := by rw [constant_average g k l₀ (hk l₀) (hcount l₀)]
      _ = 0 := by rw [Matrix.mul_assoc,within_average g k X hX l₀,Matrix.mul_zero]
  have he l : centered g k l*X=0 := by
    rw [centered,Matrix.sub_mul,within_average g k X hX l,hp,sub_self]
  refine ⟨hp,?_⟩
  simp only [complement,Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul,he,hp,Finset.sum_const_zero,sub_zero]

/-- Original covariance acts by the noise variance on all the extra fixed
columns, irrespective of component boundaries. -/
theorem covariance_within {F : Type*} [Fintype F] [DecidableEq F]
    (g : (l : L) → I → Fin (m l)) (X : Matrix I F ℝ)
    (hX : ∀ l, (incidence g l).transpose*X=0) (t : ℝ) (u : L → ℝ) : covariance g t u*X=t • X := by
  simp only [covariance,Matrix.add_mul,Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_assoc,hX,Matrix.mul_zero,smul_zero,Finset.sum_const_zero,add_zero]

end BalancedIncidenceProjection
end ResidualProcesses

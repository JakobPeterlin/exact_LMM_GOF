import ResidualProcesses.ScalarFRankLaw
import ResidualProcesses.QuantileEnergy

/-! Retained F columns on the repeated three-profile grid: fixed positive
smoothing scales, closed indicators and the implemented relative scales
c/I, where I is the implemented 95th-5th ceiling-quantile range of the
fitted F ordering, with its full-range and indicator fallbacks. For the
F ordering this range is exactly 2|fitted slope|. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFColumns
open BalancedCrossedCounts RepeatedProfileDesign EmpiricalOrderQuantile QuantileEnergy
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The fitted F ordering (fixed-part fitted values) indexed as the grid. -/
noncomputable def ordering (m : L → ℕ) (s : ℕ) (alpha beta : ℝ) :
    Fin (Fintype.card (Obs m (3*s))) → ℝ :=
  fun i ↦ alpha+beta*profile s ((Fintype.equivFin (Obs m (3*s))).symm i).2

/-- The implemented central range of the fitted F ordering, including the
full-range fallback of `orderingInterval`. -/
noncomputable def interval (m : L → ℕ) (s : ℕ) (alpha beta : ℝ) : ℝ :=
  if h : 0 < Fintype.card (Obs m (3*s)) then orderingInterval h (ordering m s alpha beta) else 0

/-- Column types retained in the F test. -/
inductive Column
  | fixed (lam : ℝ)
  | indicator
  | relative (c : ℝ)

/-- Admissible columns have positive fixed scale or positive multiplier. -/
def Column.Valid : Column → Prop
  | Column.fixed lam => 0 < lam
  | Column.indicator => True
  | Column.relative c => 0 < c

/-- Indicator flag, given the realised implemented range. The relative rule
falls back to the indicator when the range is zero. -/
noncomputable def Column.flag : Column → ℝ → Bool
  | Column.fixed _, _ => false
  | Column.indicator, _ => true
  | Column.relative _, I => !decide (0 < I)

/-- Smoothing scale, given the realised implemented range. -/
noncomputable def Column.scale : Column → ℝ → ℝ
  | Column.fixed lam, _ => lam
  | Column.indicator, _ => 1
  | Column.relative c, I => if 0 < I then c/I else 1

theorem Column.scale_pos (col : Column) (h : col.Valid) (I : ℝ) : 0 < col.scale I := by
  cases col with
  | fixed lam => exact h
  | indicator => exact one_pos
  | relative c =>
    simp only [Column.scale]
    split_ifs with hI
    · exact div_pos h hI
    · exact one_pos

/-- The relative column is exactly the implemented rule: quintic smoothing
at c/I if the range is positive and the closed indicator otherwise. -/
theorem relative_weight (c I x : ℝ) :
    OmittedSlopeFWeights.weight ((Column.relative c).flag I) ((Column.relative c).scale I) x=
      if 0 < I then QuinticSmoothing.sigma (c/I) x else SmoothedGridContrasts.indicator x := by
  by_cases hI : 0 < I <;> simp [Column.flag,Column.scale,OmittedSlopeFWeights.weight,hI]

/-! ### The implemented range of the F ordering -/

/-- A value with at least j+1 copies at or below it, and no smaller value,
is the j-th order statistic. -/
theorem sorted_eq_min {N : ℕ} (v : Fin N → ℝ) (a : ℝ) (hmin : ∀ i, a ≤ v i) (j : Fin N)
    (hcount : j.val+1 ≤ (univ.filter (fun i ↦ v i ≤ a)).card) :
    v (Tuple.sort v j)=a := by
  apply le_antisymm _ (hmin _)
  by_contra hlt
  have hlt' : a < v (Tuple.sort v j) := lt_of_not_ge hlt
  have hc : (univ.filter (fun i ↦ v i ≤ a)).card=(univ.filter (fun i ↦ v (Tuple.sort v i) ≤ a)).card := by
    simpa only [Finset.card_filter] using
      (Equiv.sum_comp (Tuple.sort v) (fun i ↦ if v i ≤ a then (1 : ℕ) else 0)).symm
  have hsub : univ.filter (fun i ↦ v (Tuple.sort v i) ≤ a) ⊆ Iio j := by
    intro i hi
    apply mem_Iio.mpr
    by_contra hji
    have hm := Tuple.monotone_sort v (le_of_not_gt hji)
    have hle := (mem_filter.mp hi).2
    change v (Tuple.sort v j) ≤ v (Tuple.sort v i) at hm
    linarith
  have hcard := card_le_card hsub
  rw [Fin.card_Iio] at hcard
  omega

/-- Symmetrically for the largest value. -/
theorem sorted_eq_max {N : ℕ} (v : Fin N → ℝ) (b : ℝ) (hmax : ∀ i, v i ≤ b) (j : Fin N)
    (hcount : N ≤ j.val+(univ.filter (fun i ↦ b ≤ v i)).card) :
    v (Tuple.sort v j)=b := by
  apply le_antisymm (hmax _)
  by_contra hlt
  have hlt' : v (Tuple.sort v j) < b := lt_of_not_ge hlt
  have hc : (univ.filter (fun i ↦ b ≤ v i)).card=(univ.filter (fun i ↦ b ≤ v (Tuple.sort v i))).card := by
    simpa only [Finset.card_filter] using
      (Equiv.sum_comp (Tuple.sort v) (fun i ↦ if b ≤ v i then (1 : ℕ) else 0)).symm
  have hsub : univ.filter (fun i ↦ b ≤ v (Tuple.sort v i)) ⊆ Ioi j := by
    intro i hi
    apply mem_Ioi.mpr
    by_contra hij
    have hm := Tuple.monotone_sort v (le_of_not_gt hij)
    have hle := (mem_filter.mp hi).2
    change v (Tuple.sort v i) ≤ v (Tuple.sort v j) at hm
    linarith
  have hcard := card_le_card hsub
  rw [Fin.card_Ioi] at hcard
  have hj := j.isLt
  omega

/-- Sums of a function of the repeated profile over the observation grid. -/
theorem profile_sum (m : L → ℕ) (s : ℕ) (f : ℝ → ℝ) :
    (∑ o : Obs m (3*s), f (profile s o.2))=
      (Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ)*(f (-1)+f 0+f 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Fintype.sum_equiv (finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm
    (fun j ↦ f (profile s j)) (fun p ↦ f (ThreeProfileDesign.profile p.1)) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp [ThreeProfileDesign.profile,Fin.sum_univ_succ]
  ring

/-- Counts on the grid index equal counts over observations. -/
theorem grid_count (m : L → ℕ) (s : ℕ) (p : (Obs m (3*s)) → Prop) [DecidablePred p] :
    ((univ.filter (fun i : Fin (Fintype.card (Obs m (3*s))) ↦
      p ((Fintype.equivFin (Obs m (3*s))).symm i))).card : ℝ)=
      ∑ o : Obs m (3*s), if p o then (1 : ℝ) else 0 := by
  rw [Finset.card_filter,Nat.cast_sum]
  rw [← Equiv.sum_comp (Fintype.equivFin (Obs m (3*s)))]
  simp only [Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro o _
  split_ifs <;> simp

theorem obs_card (m : L → ℕ) (s : ℕ) :
    (Fintype.card (Obs m (3*s)) : ℝ)=3*((Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ)) := by
  simp only [Obs,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Exact implemented range of the fitted F ordering: twice the absolute
fitted slope, for every grid with positive replication. -/
theorem interval_eq (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (alpha beta : ℝ) :
    interval m s alpha beta=2*|beta| := by
  have : Nonempty (BalancedDesign.Cells m) := ⟨fun r ↦ ⟨0,hm r⟩⟩
  have hN : 0 < Fintype.card (Obs m (3*s)) := by
    have : Nonempty (Obs m (3*s)) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,by omega⟩)⟩
    exact Fintype.card_pos
  have hC : (0 : ℝ) < (Fintype.card (BalancedDesign.Cells m) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let v := ordering m s alpha beta
  let N := Fintype.card (Obs m (3*s))
  have hNR : (N : ℝ)=3*((Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ)) := obs_card m s
  have hprof (o : Obs m (3*s)) : profile s o.2=-1 ∨ profile s o.2=0 ∨ profile s o.2=1 := by
    unfold profile ThreeProfileDesign.profile
    have h3 := ((finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm o.2).1.isLt
    interval_cases h : (((finProdFinEquiv : Fin 3 × Fin s ≃ Fin (3*s)).symm o.2).1.val) <;> norm_num
  have hval (i : Fin N) : alpha-|beta| ≤ v i ∧ v i ≤ alpha+|beta| := by
    change alpha-|beta| ≤ alpha+beta*profile s ((Fintype.equivFin (Obs m (3*s))).symm i).2 ∧
      alpha+beta*profile s ((Fintype.equivFin (Obs m (3*s))).symm i).2 ≤ alpha+|beta|
    rcases hprof ((Fintype.equivFin (Obs m (3*s))).symm i) with h | h | h <;> rw [h] <;>
      constructor <;> nlinarith [abs_nonneg beta,le_abs_self beta,neg_abs_le beta]
  -- counts at the two extremes
  have hlowcount : (Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ) ≤
      ((univ.filter (fun i ↦ v i ≤ alpha-|beta|)).card : ℝ) := by
    have he := grid_count m s (fun o ↦ alpha+beta*profile s o.2 ≤ alpha-|beta|)
    change ((univ.filter (fun i ↦ v i ≤ alpha-|beta|)).card : ℝ)=_ at he
    rw [he]
    have hf := profile_sum m s (fun x ↦ if alpha+beta*x ≤ alpha-|beta| then (1 : ℝ) else 0)
    rw [hf]
    have hge : (1 : ℝ) ≤ (if alpha+beta*(-1) ≤ alpha-|beta| then (1 : ℝ) else 0)+
        (if alpha+beta*0 ≤ alpha-|beta| then (1 : ℝ) else 0)+
        (if alpha+beta*1 ≤ alpha-|beta| then (1 : ℝ) else 0) := by
      rcases le_total 0 beta with hb | hb
      · have h1 : alpha+beta*(-1) ≤ alpha-|beta| := by rw [abs_of_nonneg hb]; linarith
        simp only [h1,ite_true]
        have h2 : (0 : ℝ) ≤ (if alpha+beta*0 ≤ alpha-|beta| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ (if alpha+beta*1 ≤ alpha-|beta| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · have h1 : alpha+beta*1 ≤ alpha-|beta| := by rw [abs_of_nonpos hb]; linarith
        simp only [h1,ite_true]
        have h2 : (0 : ℝ) ≤ (if alpha+beta*0 ≤ alpha-|beta| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ (if alpha+beta*(-1) ≤ alpha-|beta| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
    nlinarith [mul_pos hC hsR]
  have hhighcount : (Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ) ≤
      ((univ.filter (fun i ↦ alpha+|beta| ≤ v i)).card : ℝ) := by
    have he := grid_count m s (fun o ↦ alpha+|beta| ≤ alpha+beta*profile s o.2)
    change ((univ.filter (fun i ↦ alpha+|beta| ≤ v i)).card : ℝ)=_ at he
    rw [he]
    have hf := profile_sum m s (fun x ↦ if alpha+|beta| ≤ alpha+beta*x then (1 : ℝ) else 0)
    rw [hf]
    have hge : (1 : ℝ) ≤ (if alpha+|beta| ≤ alpha+beta*(-1) then (1 : ℝ) else 0)+
        (if alpha+|beta| ≤ alpha+beta*0 then (1 : ℝ) else 0)+
        (if alpha+|beta| ≤ alpha+beta*1 then (1 : ℝ) else 0) := by
      rcases le_total 0 beta with hb | hb
      · have h1 : alpha+|beta| ≤ alpha+beta*1 := by rw [abs_of_nonneg hb]; linarith
        simp only [h1,ite_true]
        have h2 : (0 : ℝ) ≤ (if alpha+|beta| ≤ alpha+beta*0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ (if alpha+|beta| ≤ alpha+beta*(-1) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · have h1 : alpha+|beta| ≤ alpha+beta*(-1) := by rw [abs_of_nonpos hb]; linarith
        simp only [h1,ite_true]
        have h2 : (0 : ℝ) ≤ (if alpha+|beta| ≤ alpha+beta*0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ (if alpha+|beta| ≤ alpha+beta*1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
    nlinarith [mul_pos hC hsR]
  -- the two implemented order statistics
  have hlo : lower hN v=alpha-|beta| := by
    unfold lower quantile
    apply sorted_eq_min v _ (fun i ↦ (hval i).1)
    have hb := index_bounds N hN (1/20) (by norm_num) (by norm_num)
    have hidx : ((index N hN (1/20) (by norm_num) (by norm_num)).val : ℝ)+1 ≤
        (Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ) := by
      have h1 := hb.1
      have hint : ((index N hN (1/20) (by norm_num) (by norm_num)).val : ℝ)+1 ≤
          (Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ) ↔
          (index N hN (1/20) (by norm_num) (by norm_num)).val+1 ≤
          Fintype.card (BalancedDesign.Cells m)*s := by
        constructor
        · intro h; exact_mod_cast h
        · intro h; exact_mod_cast h
      apply hint.mpr
      have hlt : ((index N hN (1/20) (by norm_num) (by norm_num)).val : ℝ) <
          (Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ) := by
        rw [hNR] at h1
        nlinarith [mul_pos hC hsR]
      have hlt' : (index N hN (1/20) (by norm_num) (by norm_num)).val <
          Fintype.card (BalancedDesign.Cells m)*s := by exact_mod_cast hlt
      omega
    have hc := hidx.trans hlowcount
    exact_mod_cast hc
  have hup : upper hN v=alpha+|beta| := by
    unfold upper quantile
    apply sorted_eq_max v _ (fun i ↦ (hval i).2)
    have hb := index_bounds N hN (19/20) (by norm_num) (by norm_num)
    have hidx : (N : ℝ) ≤ ((index N hN (19/20) (by norm_num) (by norm_num)).val : ℝ)+
        (Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ) := by
      have h2 := hb.2
      have hgt : 2*((Fintype.card (BalancedDesign.Cells m) : ℝ)*(s : ℝ)) <
          ((index N hN (19/20) (by norm_num) (by norm_num)).val : ℝ)+1 := by
        rw [hNR] at h2
        nlinarith [mul_pos hC hsR]
      have hgt' : 2*(Fintype.card (BalancedDesign.Cells m)*s) <
          (index N hN (19/20) (by norm_num) (by norm_num)).val+1 := by exact_mod_cast hgt
      have hN' : N=3*(Fintype.card (BalancedDesign.Cells m)*s) := by
        have := hNR
        exact_mod_cast this
      have hle : N ≤ (index N hN (19/20) (by norm_num) (by norm_num)).val+
          Fintype.card (BalancedDesign.Cells m)*s := by omega
      exact_mod_cast hle
    have hc : (N : ℝ) ≤ ((index N hN (19/20) (by norm_num) (by norm_num)).val : ℝ)+
        ((univ.filter (fun i ↦ alpha+|beta| ≤ v i)).card : ℝ) := by linarith
    exact_mod_cast hc
  -- assemble, with the full-range fallback when the slope is zero
  unfold interval
  simp only [hN,dite_true]
  change orderingInterval hN v=2*|beta|
  by_cases hb : beta=0
  · have hconst (i : Fin N) : v i=alpha := by
      change alpha+beta*_=alpha
      rw [hb,zero_mul,add_zero]
    unfold orderingInterval
    rw [hlo,hup,hb,abs_zero]
    simp [hconst]
  · have hpos : 0 < upper hN v-lower hN v := by
      rw [hlo,hup]
      have := abs_pos.mpr hb
      linarith
    rw [ordering_interval_of_positive hN v hpos,hlo,hup]
    ring

end ScalarFColumns
end ResidualProcesses

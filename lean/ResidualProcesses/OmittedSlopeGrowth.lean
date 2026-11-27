import ResidualProcesses.OmittedSlopeGeometry
import ResidualProcesses.BalancedCrossedGrowth
import ResidualProcesses.BalancedOneLevelLikelihood

/-! Native omitted-slope dimensions and their growth, without imposing
relative growth rates on the crossed group counts. -/
open Matrix Filter Topology Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeGrowth
open BalancedCrossedCounts BalancedCrossedGrowth RepeatedProfileDesign
open OmittedSlopeGeometry OrthogonalBlockBasis
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Omitted-slope contrast degrees are exactly m_l-1 on the native rows. -/
theorem E_dimension (m : L → ℕ) (hm : ∀ l, 0 < m l) (s : ℕ) (hs : 0 < s) (l : L) :
    dimension (E m (3*s) (profile s) l)=m l-1 := by
  have hq := E_projector m (3*s) (profile s) l
  rw [dimension_rank _ hq.1 hq.2]
  have hd := E_rank m hm (3*s) (profile s) (repeated_energy_positive s hs) l
  omega

/-- Exact original pure-error degrees in additive form avoids any hidden
positivity assumption in truncated natural subtraction. -/
theorem H_dimension (m : L → ℕ) (hm : ∀ l, 0 < m l) (s : ℕ) (hs : 0 < s) (l : L) :
    dimension (H m (3*s) (profile s) l)+m l+1+∑ r, (m r-1)=Fintype.card (Obs m (3*s)) := by
  have hq := H_projector m hm (3*s) (by omega) (profile s) (sum_profile s) l
  rw [dimension_rank _ hq.1 hq.2]
  exact H_rank m hm (3*s) (by omega) (profile s) (sum_profile s) (repeated_energy_positive s hs) l

/-- The pure-error fraction tends to one with every factor count growing. -/
theorem H_fraction [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L) :
    Tendsto (fun n ↦ (dimension (H (m n) (3*s n) (profile (s n)) l) : ℝ)/
      (Fintype.card (Obs (m n) (3*s n)) : ℝ)) atTop (𝓝 1) := by
  have hp n : 0 < 3*s n := by have := hs n; omega
  have hn n : (0 : ℝ) < Fintype.card (Obs (m n) (3*s n)) := by
    exact_mod_cast observation_positive (m n) (hm n) (3*s n) (hp n)
  have hg := group_fraction_zero m hm (fun n ↦ 3*s n) hp hmlim l
  have hf := factor_sum_fraction_zero m hm (fun n ↦ 3*s n) hp hmlim
  have ho : Tendsto (fun n ↦ 1/(Fintype.card (Obs (m n) (3*s n)) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (observation_growth m hm _ hp l (hmlim l)))
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hg.add ho).add hf)
  simp only [zero_add,sub_zero] at hr
  convert hr using 1
  funext n
  have hd : (dimension (H (m n) (3*s n) (profile (s n)) l) : ℝ)+(m n l : ℝ)+1+
      ((∑ r, (m n r-1) : ℕ) : ℝ)=(Fintype.card (Obs (m n) (3*s n)) : ℝ) := by
    exact_mod_cast H_dimension (m n) (hm n) (s n) (hs n) l
  have he : (dimension (H (m n) (3*s n) (profile (s n)) l) : ℝ)=
      (Fintype.card (Obs (m n) (3*s n)) : ℝ)-((m n l : ℝ)+1+((∑ r, (m n r-1) : ℕ) : ℝ)) := by linarith
  change (dimension (H (m n) (3*s n) (profile (s n)) l) : ℝ)/
    (Fintype.card (Obs (m n) (3*s n)) : ℝ)=_
  rw [he,sub_div,div_self (hn n).ne']
  ring

/-- Both constructed residual dimensions diverge. -/
theorem dimensions_growth [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L) :
    Tendsto (fun n ↦ dimension (E (m n) (3*s n) (profile (s n)) l)) atTop atTop ∧
    Tendsto (fun n ↦ dimension (H (m n) (3*s n) (profile (s n)) l)) atTop atTop := by
  constructor
  · simpa only [E_dimension _ (hm _) _ (hs _)] using
      BalancedOneLevelLikelihood.factor_degrees_growth (fun n ↦ m n l) (hmlim l)
  · apply nat_growth_from_ratio (fun n ↦ dimension (H (m n) (3*s n) (profile (s n)) l))
      (fun n ↦ Fintype.card (Obs (m n) (3*s n)))
    · intro n
      exact observation_positive (m n) (hm n) (3*s n) (by have := hs n; omega)
    · exact observation_growth m hm _ (fun n ↦ by have := hs n; omega) l (hmlim l)
    · exact H_fraction m hm s hs hmlim l

/-- The inflated eigenvalue's normalized slope contribution has the exact
coefficient kappa(1-1/m_l), before taking any limit. -/
theorem slope_energy_fraction (m : L → ℕ) (hm : ∀ l, 0 < m l) (s : ℕ) (hs : 0 < s) (l : L) :
    (dimension (E m (3*s) (profile s) l) : ℝ)*slopeScale m (3*s) (profile s) l/
      (Fintype.card (Obs m (3*s)) : ℝ)=(2/3 : ℝ)*(1-1/(m l : ℝ)) := by
  have hn : (Fintype.card (Obs m (3*s)) : ℝ)≠0 := by
    exact_mod_cast (observation_positive m hm (3*s) (by omega)).ne'
  have hm' : (m l : ℝ)≠0 := by exact_mod_cast (hm l).ne'
  rw [E_dimension m hm s hs l,repeated_slope_scale,groupSize,Nat.cast_sub (Nat.succ_le_of_lt (hm l)),Nat.cast_one]
  field_simp
  <;> ring

end OmittedSlopeGrowth
end ResidualProcesses

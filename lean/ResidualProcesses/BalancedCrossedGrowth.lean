import ResidualProcesses.BalancedCrossedNoiseComparison

/-! Growth consequences of original complete crossing, with arbitrary
relative group-count growth and positive equal replication. In particular
rank-sized degree fractions vanish without a logarithmic balance restriction. -/

open Matrix Finset Filter Topology
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedCrossedGrowth

open BalancedCrossedCounts

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Actual group size is replication times the product of all other levels. -/
theorem group_size_product (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (l : L) :
    groupSize m rep l=(rep : ℝ)*∏ r ∈ Finset.univ.erase l, (m r : ℝ) := by
  have hn : (Fintype.card (Obs m rep) : ℝ)=(∏ r, (m r : ℝ))*(rep : ℝ) := by
    simp [Obs,BalancedDesign.Cells,Fintype.card_pi,Nat.cast_prod]
  rw [groupSize,hn,← Finset.mul_prod_erase Finset.univ (fun r ↦ (m r : ℝ)) (Finset.mem_univ l)]
  have hl : (m l : ℝ)≠0 := by exact_mod_cast (hm l).ne'
  field_simp

/-- One observation in every complete cell already makes a group's size
at least the group count at any other level. -/
theorem group_size_ge_other (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l r : L) (hlr : r≠l) : (m r : ℝ) ≤ groupSize m rep l := by
  rw [group_size_product m hm rep l]
  have hrep' : (1 : ℝ) ≤ rep := by exact_mod_cast hrep
  have hprodNat : m r ≤ ∏ j ∈ Finset.univ.erase l, m j :=
    Finset.single_le_prod (fun j _ ↦ hm j) (Finset.mem_erase.mpr ⟨hlr,Finset.mem_univ r⟩)
  have hprod : (m r : ℝ) ≤ ∏ j ∈ Finset.univ.erase l, (m j : ℝ) := by exact_mod_cast hprodNat
  exact hprod.trans (le_mul_of_one_le_left (Finset.prod_nonneg (fun j _ ↦ Nat.cast_nonneg _)) hrep')

/-- Every group size diverges when there are at least two growing levels. -/
theorem group_size_growth [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L) :
    Tendsto (fun n ↦ groupSize (m n) (rep n) l) atTop atTop := by
  obtain ⟨r,hr⟩ := exists_ne l
  exact Filter.tendsto_atTop_mono (fun n ↦ group_size_ge_other (m n) (hm n) (rep n) (hrep n) l r hr)
    (tendsto_natCast_atTop_atTop.comp (hmlim r))

/-- The group-count fraction vanishes without comparing the relative rates
of growth at different levels. -/
theorem group_fraction_zero [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L) :
    Tendsto (fun n ↦ (m n l : ℝ)/(Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 0) := by
  have hh := tendsto_const_nhds.div_atTop (group_size_growth m hm rep hrep hmlim l)
    (a := (1 : ℝ))
  simpa only [groupSize,one_div_div] using hh

/-- Centred-factor degrees have a vanishing fraction of original observations. -/
theorem factor_fraction_zero [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l : L) :
    Tendsto (fun n ↦ ((m n l-1 : ℕ) : ℝ)/(Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (group_fraction_zero m hm rep hrep hmlim l)
  · intro n
    positivity
  · intro n
    exact div_le_div_of_nonneg_right (show ((m n l-1 : ℕ) : ℝ) ≤ (m n l : ℝ) from Nat.cast_le.mpr (Nat.sub_le (m n l) 1)) (Nat.cast_nonneg _)

/-- The complete observation count diverges as soon as one level does. -/
theorem observation_growth (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l)
    (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n) (l : L)
    (hmlim : Tendsto (fun n ↦ m n l) atTop atTop) :
    Tendsto (fun n ↦ Fintype.card (Obs (m n) (rep n))) atTop atTop := by
  apply Filter.tendsto_atTop_mono _ hmlim
  intro n
  have hprod : m n l ≤ ∏ j, m n j :=
    Finset.single_le_prod (fun j _ ↦ hm n j) (Finset.mem_univ l)
  have hp := hprod.trans (Nat.le_mul_of_pos_right _ (hrep n))
  simpa only [Obs,BalancedDesign.Cells,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin] using hp


/-- Positive group counts and replication give a nonempty original sample. -/
theorem observation_positive (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep) :
    0 < Fintype.card (Obs m rep) := by
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  exact Fintype.card_pos

/-- The total centred-factor degrees occupy a vanishing observation fraction. -/
theorem factor_sum_fraction_zero [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) :
    Tendsto (fun n ↦ ((∑ l, (m n l-1) : ℕ) : ℝ)/(Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero,← Finset.sum_div,Nat.cast_sum] using
    tendsto_finsetSum Finset.univ (fun l _ ↦ factor_fraction_zero m hm rep hrep hmlim l)

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- Actual ML uses all original observation degrees, whereas REML removes
exactly the original fixed column count. -/
theorem likelihood_degrees (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (l₀ : L) (X : Matrix (Obs m rep) F ℝ)
    (hX : ∀ l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups m rep) l).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec) (restricted : Bool) :
    BalancedCrossedNoiseComparison.degrees restricted m rep X+
      (if restricted then Fintype.card F+1 else 0)=Fintype.card (Obs m rep) := by
  have hh := BalancedCrossedFixedSpectrum.error_dimension m hm rep hrep l₀ X hX hXi
  change BalancedCrossedLikelihood.errorDegrees m rep X+Fintype.card F+1+∑ l, (m l-1)=_ at hh
  cases restricted <;> simp only [BalancedCrossedNoiseComparison.degrees,Bool.false_eq_true,ite_false,ite_true,add_zero] <;> omega

/-- Removing all factor and fixed directions still leaves asymptotically
all original observations as pure-error degrees. -/
theorem error_fraction_one [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (X : (n : ℕ) → Matrix (Obs (m n) (rep n)) F ℝ)
    (hX : ∀ n l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (m n) (rep n)) l).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec) :
    Tendsto (fun n ↦ (BalancedCrossedLikelihood.errorDegrees (m n) (rep n) (X n) : ℝ)/
      (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 1) := by
  have hN : Tendsto (fun n ↦ (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (observation_growth m hm rep hrep l₀ (hmlim l₀))
  have hf : Tendsto (fun n ↦ ((Fintype.card F : ℝ)+1)/(Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (hf.add (factor_sum_fraction_zero m hm rep hrep hmlim))
  simp only [zero_add,sub_zero] at hh
  convert hh using 1
  funext n
  have hn : (Fintype.card (Obs (m n) (rep n)) : ℝ)≠0 := by
    exact_mod_cast (observation_positive (m n) (hm n) (rep n) (hrep n)).ne'
  have hd := BalancedCrossedFixedSpectrum.error_dimension (m n) (hm n) (rep n) (hrep n) l₀ (X n) (hX n) (hXi n)
  have hd' : (BalancedCrossedLikelihood.errorDegrees (m n) (rep n) (X n) : ℝ)+Fintype.card F+1+
      ((∑ l, (m n l-1) : ℕ) : ℝ)=Fintype.card (Obs (m n) (rep n)) := by exact_mod_cast hd
  field_simp
  linarith

/-- The denominator degrees of either original likelihood are asymptotic to n. -/
theorem degrees_fraction_one [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (X : (n : ℕ) → Matrix (Obs (m n) (rep n)) F ℝ)
    (hX : ∀ n l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (m n) (rep n)) l).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec) (restricted : Bool) :
    Tendsto (fun n ↦ (BalancedCrossedNoiseComparison.degrees restricted (m n) (rep n) (X n) : ℝ)/
      (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 1) := by
  have he := error_fraction_one m hm rep hrep hmlim l₀ X hX hXi
  have hd := factor_sum_fraction_zero m hm rep hrep hmlim
  have hN : Tendsto (fun n ↦ (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (observation_growth m hm rep hrep l₀ (hmlim l₀))
  have hf : Tendsto (fun n ↦ ((if restricted then 0 else Fintype.card F+1 : ℕ) : ℝ)/
      (Fintype.card (Obs (m n) (rep n)) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hN
  simpa only [BalancedCrossedNoiseComparison.degrees,Nat.cast_add,add_div,add_zero] using (he.add hd).add hf

/-- Pure-error degrees are asymptotic to the actual ML or REML denominator. -/
theorem error_likelihood_ratio_one [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (X : (n : ℕ) → Matrix (Obs (m n) (rep n)) F ℝ)
    (hX : ∀ n l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (m n) (rep n)) l).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec) (restricted : Bool) :
    Tendsto (fun n ↦ (BalancedCrossedLikelihood.errorDegrees (m n) (rep n) (X n) : ℝ)/
      (BalancedCrossedNoiseComparison.degrees restricted (m n) (rep n) (X n) : ℝ)) atTop (𝓝 1) := by
  have hh := (error_fraction_one m hm rep hrep hmlim l₀ X hX hXi).div
    (degrees_fraction_one m hm rep hrep hmlim l₀ X hX hXi restricted) (by norm_num : (1 : ℝ) ≠ 0)
  have hn n : (Fintype.card (Obs (m n) (rep n)) : ℝ)≠0 := by
    exact_mod_cast (observation_positive (m n) (hm n) (rep n) (hrep n)).ne'
  norm_num only [one_div,inv_one] at hh
  convert hh using 1
  funext n
  exact (div_div_div_cancel_right₀ (hn n) _ _).symm


/-- A natural-number numerator with ratio tending to one inherits the
divergence of a positive denominator. -/
theorem nat_growth_from_ratio (x y : ℕ → ℕ) (hy : ∀ n, 0 < y n)
    (hyl : Tendsto y atTop atTop) (hr : Tendsto (fun n ↦ (x n : ℝ)/(y n : ℝ)) atTop (𝓝 1)) :
    Tendsto x atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [(Filter.tendsto_atTop.1 hyl) (2*b),
    hr.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ)<1))] with n hn hnr
  have hn' : 2*(b : ℝ) ≤ y n := by exact_mod_cast hn
  have hyp : (0 : ℝ)<y n := by exact_mod_cast hy n
  have hh := (lt_div_iff₀ hyp).mp hnr
  have hb : (b : ℝ) ≤ x n := by linarith
  exact_mod_cast hb

/-- Actual error degrees diverge even for arbitrarily unbalanced growth
rates among the crossed levels. -/
theorem error_degrees_growth [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (X : (n : ℕ) → Matrix (Obs (m n) (rep n)) F ℝ)
    (hX : ∀ n l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (m n) (rep n)) l).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec) :
    Tendsto (fun n ↦ BalancedCrossedLikelihood.errorDegrees (m n) (rep n) (X n)) atTop atTop :=
  nat_growth_from_ratio _ _ (fun n ↦ observation_positive (m n) (hm n) (rep n) (hrep n))
    (observation_growth m hm rep hrep l₀ (hmlim l₀)) (error_fraction_one m hm rep hrep hmlim l₀ X hX hXi)

/-- The denominator of either actual likelihood diverges. -/
theorem likelihood_degrees_growth [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (X : (n : ℕ) → Matrix (Obs (m n) (rep n)) F ℝ)
    (hX : ∀ n l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (m n) (rep n)) l).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec) (restricted : Bool) :
    Tendsto (fun n ↦ BalancedCrossedNoiseComparison.degrees restricted (m n) (rep n) (X n)) atTop atTop :=
  nat_growth_from_ratio _ _ (fun n ↦ observation_positive (m n) (hm n) (rep n) (hrep n))
    (observation_growth m hm rep hrep l₀ (hmlim l₀)) (degrees_fraction_one m hm rep hrep hmlim l₀ X hX hXi restricted)

/-- Every factor degree is negligible relative to either native likelihood
denominator, not just the original observation count. -/
theorem factor_likelihood_fraction_zero [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (X : (n : ℕ) → Matrix (Obs (m n) (rep n)) F ℝ)
    (hX : ∀ n l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (m n) (rep n)) l).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec) (restricted : Bool) (l : L) :
    Tendsto (fun n ↦ ((m n l-1 : ℕ) : ℝ)/
      (BalancedCrossedNoiseComparison.degrees restricted (m n) (rep n) (X n) : ℝ)) atTop (𝓝 0) := by
  have hh := (factor_fraction_zero m hm rep hrep hmlim l).div
    (degrees_fraction_one m hm rep hrep hmlim l₀ X hX hXi restricted) (by norm_num : (1 : ℝ) ≠ 0)
  have hn n : (Fintype.card (Obs (m n) (rep n)) : ℝ)≠0 := by
    exact_mod_cast (observation_positive (m n) (hm n) (rep n) (hrep n)).ne'
  norm_num only [zero_div] at hh
  convert hh using 1
  funext n
  exact (div_div_div_cancel_right₀ (hn n) _ _).symm

end BalancedCrossedGrowth
end ResidualProcesses

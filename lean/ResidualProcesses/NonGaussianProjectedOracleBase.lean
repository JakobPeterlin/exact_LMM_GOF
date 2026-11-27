import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Probability.Moments.Variance

/-! # Block permutations of the errors (oracle projected process, non-Gaussian errors)

Observations are partitioned into the finest groups by `grp : ι → G`. A `BlockPerm` is one
permutation of each finest group; it acts on error vectors by `x ↦ x ∘ blockPerm σ`. Block means
and everything computed from them are invariant, and the within-group deviations of a
block-permuted vector are the permuted deviations (`withinDev_comp`). Averaging over block
permutations (`blockAvg`) replaces conditioning on the within-group multisets of the errors;
the blocks are independent uniform permutations (`blockAvg_prod`). An iid product law is
invariant under every permutation of the coordinates (`pi_map_comp_perm`). -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace ResidualProcesses
namespace NonGaussianProjectedOracle

/-- The uniform average over all permutations of a finite type. -/
noncomputable def permAvg {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α → ℝ) : ℝ :=
  (∑ π, f π) / (Fintype.card (Equiv.Perm α) : ℝ)

section Blocks

set_option linter.unusedSectionVars false

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] (grp : ι → G)

/-- One permutation of each block (finest group). -/
abbrev BlockPerm := (g : G) → Equiv.Perm {i // grp i = g}

/-- The permutation of the observations induced by within-block permutations. -/
def blockPerm (σ : BlockPerm grp) : Equiv.Perm ι :=
  ((Equiv.sigmaFiberEquiv grp).symm.trans (Equiv.Perm.sigmaCongrRight σ)).trans
    (Equiv.sigmaFiberEquiv grp)

theorem blockPerm_apply (σ : BlockPerm grp) (i : ι) :
    blockPerm grp σ i = (σ (grp i) ⟨i, rfl⟩).val := rfl

theorem blockPerm_fiber (σ : BlockPerm grp) (g : G) (j : {i // grp i = g}) :
    blockPerm grp σ j.val = (σ g j).val := by
  obtain ⟨i, hi⟩ := j
  subst hi
  rfl

theorem grp_blockPerm (σ : BlockPerm grp) (i : ι) : grp (blockPerm grp σ i) = grp i :=
  (σ (grp i) ⟨i, rfl⟩).property

/-- The size of block `g`. -/
def blockCard (g : G) : ℕ := Fintype.card {i // grp i = g}

/-- The mean of `x` over block `g`. -/
noncomputable def blockMean (x : ι → ℝ) (g : G) : ℝ :=
  (∑ j : {i // grp i = g}, x j) / blockCard grp g

/-- Within-block deviations `x − Qx`, `Q` the projection onto the block indicators. -/
noncomputable def withinDev (x : ι → ℝ) : ι → ℝ := fun i ↦ x i - blockMean grp x (grp i)

/-- Block sums are invariant under block permutations. -/
theorem blockSum_comp (σ : BlockPerm grp) (x : ι → ℝ) (g : G) :
    ∑ j : {i // grp i = g}, x (blockPerm grp σ j) = ∑ j : {i // grp i = g}, x j := by
  simp only [blockPerm_fiber]
  exact Equiv.sum_comp (σ g) (fun j ↦ x j)

theorem blockMean_comp (σ : BlockPerm grp) (x : ι → ℝ) (g : G) :
    blockMean grp (x ∘ blockPerm grp σ) g = blockMean grp x g := by
  unfold blockMean
  simp only [Function.comp_apply, blockSum_comp]

theorem withinDev_comp (σ : BlockPerm grp) (x : ι → ℝ) (i : ι) :
    withinDev grp (x ∘ blockPerm grp σ) i = withinDev grp x (blockPerm grp σ i) := by
  unfold withinDev
  rw [blockMean_comp, grp_blockPerm grp σ i]
  rfl

/-- Within-block deviations sum to zero over every block. -/
theorem block_sum_withinDev (x : ι → ℝ) (g : G) :
    ∑ j : {i // grp i = g}, withinDev grp x j = 0 := by
  by_cases hne : Nonempty {i // grp i = g}
  · have hcard : (blockCard grp g : ℝ) ≠ 0 := by
      unfold blockCard
      exact_mod_cast Fintype.card_ne_zero
    simp only [withinDev, Finset.sum_sub_distrib]
    have : ∀ j : {i // grp i = g}, blockMean grp x (grp j) = blockMean grp x g :=
      fun j ↦ by rw [j.property]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold blockMean
    change _ - (blockCard grp g : ℝ) * _ = 0
    field_simp
    ring
  · rw [not_nonempty_iff] at hne
    exact Finset.sum_of_isEmpty _

/-- The uniform average over block permutations. -/
noncomputable def blockAvg (f : BlockPerm grp → ℝ) : ℝ :=
  (∑ σ, f σ) / (Fintype.card (BlockPerm grp) : ℝ)

theorem blockAvg_prod (F : (g : G) → Equiv.Perm {i // grp i = g} → ℝ) :
    blockAvg grp (fun σ ↦ ∏ g, F g (σ g)) = ∏ g, permAvg (F g) := by
  unfold blockAvg permAvg
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_div_distrib]

theorem blockAvg_mono {f f' : BlockPerm grp → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    blockAvg grp f ≤ blockAvg grp f' := by
  unfold blockAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ ↦ h σ)) (by positivity)

theorem blockAvg_const (a : ℝ) : blockAvg grp (fun _ ↦ a) = a := by
  unfold blockAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (BlockPerm grp) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem blockAvg_add (f f' : BlockPerm grp → ℝ) :
    blockAvg grp (fun σ ↦ f σ + f' σ) = blockAvg grp f + blockAvg grp f' := by
  unfold blockAvg
  rw [Finset.sum_add_distrib, add_div]

theorem blockAvg_sum {κ : Type*} (S : Finset κ) (f : κ → BlockPerm grp → ℝ) :
    blockAvg grp (fun σ ↦ ∑ c ∈ S, f c σ) = ∑ c ∈ S, blockAvg grp (f c) := by
  unfold blockAvg
  rw [Finset.sum_comm, Finset.sum_div]

theorem blockAvg_smul (a : ℝ) (f : BlockPerm grp → ℝ) :
    blockAvg grp (fun σ ↦ a * f σ) = a * blockAvg grp f := by
  unfold blockAvg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem blockAvg_nonneg {f : BlockPerm grp → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ blockAvg grp f := by
  unfold blockAvg
  exact div_nonneg (Finset.sum_nonneg (fun σ _ ↦ h σ)) (by positivity)

end Blocks

section Law

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem measurable_comp_perm (τ : Equiv.Perm ι) :
    Measurable (fun x : ι → ℝ ↦ x ∘ τ) :=
  measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (τ i))

/-- An iid product law is invariant under every permutation of the coordinates. -/
theorem pi_map_comp_perm (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : Equiv.Perm ι) :
    (Measure.pi (fun _ : ι ↦ μ)).map (fun x ↦ x ∘ τ) = Measure.pi (fun _ ↦ μ) := by
  have h := measurePreserving_arrowCongr' (fun _ : ι ↦ μ) (fun _ : ι ↦ μ) τ.symm
    (MeasurableEquiv.refl ℝ) (fun _ ↦ MeasurePreserving.id μ)
  have he : (MeasurableEquiv.arrowCongr' τ.symm (MeasurableEquiv.refl ℝ) : (ι → ℝ) → ι → ℝ) =
      fun x ↦ x ∘ τ := by
    funext x i
    rfl
  rw [← he]
  exact h.map_eq

/-- Data independent of iid errors: the joint law is invariant under permutations of the
errors. -/
theorem law_comp_perm (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → E) (ε : Ω → ι → ℝ)
    (hZ : Measurable Z) (hε : Measurable ε) (hind : IndepFun Z ε P)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hlaw : P.map ε = Measure.pi (fun _ ↦ μ))
    (τ : Equiv.Perm ι) :
    P.map (fun ω ↦ (Z ω, ε ω ∘ τ)) = P.map (fun ω ↦ (Z ω, ε ω)) := by
  have hm := measurable_comp_perm τ
  have h1 : P.map (fun ω ↦ (Z ω, ε ω ∘ τ)) =
      (P.map (fun ω ↦ (Z ω, ε ω))).map (Prod.map id (fun x ↦ x ∘ τ)) := by
    rw [Measure.map_map (measurable_id.prodMap hm) (hZ.prodMk hε)]
    rfl
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hε.aemeasurable).mp hind
  rw [h1, hjoint, ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, hlaw,
    pi_map_comp_perm]

end Law

end NonGaussianProjectedOracle
end ResidualProcesses

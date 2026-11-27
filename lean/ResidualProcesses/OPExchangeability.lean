import ResidualProcesses.WeakRankCalibration

/-! # Exchangeability of a statistic under a finite invariance group

`G` is a finite group acting on a measurable space `E` by measurable maps `act g`, as a right action
(`act 1 = id`, `act h (act g x) = act (g * h) x`, the form of precomposition by permutations), `μ` a
`G`-invariant probability law on `E` and `f : E → F` measurable. For `B` independent uniform group
elements `g₁, …, g_B` independent of `X ∼ μ`, the vector `(f X, f (act g₁ X), …, f (act g_B X))` is
exchangeable (`exchangeable_of_invariant`), and the symmetric minimum-`p` rule applied to it is
conservative (`minp_conservative_of_invariant`, from `WeakRankCalibration.minp_exchangeable`).

Proof. Put `g₀ = 1` (`ext`). A permutation `ρ` of the `B+1` coordinates is realised on the sample
space `(Fin B → G) × E` by `Ψ (g, x) = (reorder ρ g, act (g_{ρ 0}) x)` with
`(reorder ρ g)_k = g_{ρ 0}⁻¹ * g_{ρ (k+1)}`: `vec (Ψ p) = vec p ∘ ρ` coordinatewise (`vec_reorder`),
`reorder ρ` is injective, hence a bijection of the finite set, so it preserves the uniform law
(`uniform_map_bijective`), and `act (g_{ρ 0})` preserves `μ` for every `g`, so `Ψ` preserves
`ν ⊗ μ` (`MeasurePreserving.skew_product`). This is Theorem 1 of `op_theory.tex` in abstract form;
`OPExactCalibration` instantiates it with within-group permutations. -/

open MeasureTheory ProbabilityTheory Finset

namespace ResidualProcesses
namespace OPExchangeability

/-! ### The uniform law on a finite type -/

section Uniform

variable (α : Type*) [Fintype α] [MeasurableSpace α]

/-- The uniform probability law on a finite type. -/
noncomputable def uniform : Measure α := (Fintype.card α : ENNReal)⁻¹ • Measure.count

variable {α}

theorem uniform_singleton [MeasurableSingletonClass α] (a : α) :
    uniform α {a} = (Fintype.card α : ENNReal)⁻¹ := by
  simp [uniform, Measure.count_singleton]

instance uniform_isProbabilityMeasure [Nonempty α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (uniform α) := by
  refine ⟨?_⟩
  have hcount : (Measure.count : Measure α) Set.univ = Fintype.card α := by
    rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ]
  have hne : (Fintype.card α : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [uniform, Measure.smul_apply, hcount, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

/-- A bijection of a finite type preserves the uniform law. -/
theorem uniform_map_bijective [MeasurableSingletonClass α] (c : α → α) (hc : Function.Bijective c) :
    (uniform α).map c = uniform α := by
  have hm : Measurable c := measurable_of_finite c
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply hm (measurableSet_singleton a)]
  have hpre : c ⁻¹' {a} = {(Equiv.ofBijective c hc).symm a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h1 : a = (Equiv.ofBijective c hc) x := by
        rw [Equiv.ofBijective_apply]; exact hx.symm
      exact ((Equiv.ofBijective c hc).symm_apply_eq.mpr h1).symm
    · intro hx
      rw [hx]
      exact (Equiv.ofBijective c hc).apply_symm_apply a
  rw [hpre, uniform_singleton, uniform_singleton]

end Uniform

/-! ### The sample-space bijection -/

section Group

variable {G : Type*} [Group G]

/-- `g` extended by the identity at index `0`. -/
def ext (B : ℕ) (g : Fin B → G) : Fin (B+1) → G := Fin.cases 1 g

@[simp] theorem ext_zero (B : ℕ) (g : Fin B → G) : ext B g 0 = 1 := rfl

@[simp] theorem ext_succ (B : ℕ) (g : Fin B → G) (k : Fin B) : ext B g k.succ = g k := by
  simp [ext]

theorem ext_injective (B : ℕ) {g g' : Fin B → G} (h : ∀ k, ext B g k = ext B g' k) : g = g' := by
  funext k
  simpa using h k.succ

/-- The group-vector part of the bijection realising the coordinate permutation `ρ`. -/
def reorder (B : ℕ) (ρ : Equiv.Perm (Fin (B+1))) (g : Fin B → G) : Fin B → G :=
  fun k ↦ (ext B g (ρ 0))⁻¹ * ext B g (ρ k.succ)

theorem reorder_injective (B : ℕ) (ρ : Equiv.Perm (Fin (B+1))) :
    Function.Injective (reorder (G := G) B ρ) := by
  intro g g' hgg'
  have hh : ext B g (ρ 0) = ext B g' (ρ 0) := by
    by_cases h0 : ρ 0 = 0
    · rw [h0]; simp
    · have hne : ρ.symm 0 ≠ 0 := by
        intro h
        apply h0
        have := congrArg ρ h
        simp at this
        exact this.symm
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne
      have hj' : ρ j.succ = 0 := by rw [hj]; simp
      have := congrFun hgg' j
      simp only [reorder, hj', ext_zero, mul_one] at this
      exact inv_injective this
  apply ext_injective B
  intro k
  obtain ⟨m, rfl⟩ : ∃ m, ρ m = k := ⟨ρ.symm k, by simp⟩
  induction m using Fin.cases with
  | zero => exact hh
  | succ j =>
    have := congrFun hgg' j
    simp only [reorder] at this
    rw [hh] at this
    exact mul_left_cancel this

end Group

/-! ### The statistic vector and its exchangeability -/

section Main

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [MeasurableSpace G]
  [MeasurableSingletonClass G]
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- The statistic vector: the actual value and the `B` transformed values. -/
def vec (act : G → E → E) (f : E → F) (B : ℕ) (p : (Fin B → G) × E) : Fin (B+1) → F :=
  fun k ↦ f (act (ext B p.1 k) p.2)

/-- The sample-space map realising the coordinate permutation `ρ`. -/
def realise (act : G → E → E) (B : ℕ) (ρ : Equiv.Perm (Fin (B+1))) (p : (Fin B → G) × E) :
    (Fin B → G) × E :=
  (reorder B ρ p.1, act (ext B p.1 (ρ 0)) p.2)

theorem vec_realise (act : G → E → E) (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g h x, act h (act g x) = act (g * h) x) (f : E → F) (B : ℕ)
    (ρ : Equiv.Perm (Fin (B+1))) (p : (Fin B → G) × E) :
    vec act f B (realise act B ρ p) = vec act f B p ∘ ρ := by
  funext k
  simp only [vec, realise, Function.comp]
  congr 1
  induction k using Fin.cases with
  | zero => rw [ext_zero, hact_one]
  | succ j => rw [ext_succ, reorder, hact_mul, mul_inv_cancel_left]

theorem measurable_act_ext (act : G → E → E) (hact_meas : ∀ g, Measurable (act g)) (B : ℕ)
    (k : Fin (B+1)) : Measurable (fun p : (Fin B → G) × E ↦ act (ext B p.1 k) p.2) := by
  have h : Measurable (fun q : E × (Fin B → G) ↦ act (ext B q.2 k) q.1) :=
    measurable_from_prod_countable_left (fun g ↦ hact_meas (ext B g k))
  exact h.comp measurable_swap

theorem vec_measurable (act : G → E → E) (hact_meas : ∀ g, Measurable (act g)) (f : E → F)
    (hf : Measurable f) (B : ℕ) : Measurable (vec act f B) :=
  measurable_pi_iff.mpr (fun k ↦ hf.comp (measurable_act_ext act hact_meas B k))

/-- `realise` preserves `uniform ⊗ μ` when every `act g` preserves `μ`. -/
theorem realise_measurePreserving (act : G → E → E) (hact_meas : ∀ g, Measurable (act g))
    (μ : Measure E) [IsProbabilityMeasure μ] (hinv : ∀ g, μ.map (act g) = μ) [Nonempty G]
    (B : ℕ) (ρ : Equiv.Perm (Fin (B+1))) :
    MeasurePreserving (realise act B ρ) ((uniform (Fin B → G)).prod μ)
      ((uniform (Fin B → G)).prod μ) := by
  set ν := uniform (Fin B → G)
  have h1 : MeasurePreserving (fun p : (Fin B → G) × E ↦ (p.1, act (ext B p.1 (ρ 0)) p.2))
      (ν.prod μ) (ν.prod μ) := by
    refine MeasurePreserving.skew_product (μb := ν) (μd := μ) (MeasurePreserving.id ν)
      (g := fun g x ↦ act (ext B g (ρ 0)) x) ?_ ?_
    · exact measurable_act_ext act hact_meas B (ρ 0)
    · exact Filter.Eventually.of_forall (fun g ↦ hinv _)
  have hre : MeasurePreserving (reorder B ρ) ν ν :=
    ⟨measurable_of_finite _, uniform_map_bijective _
      (Finite.injective_iff_bijective.mp (reorder_injective B ρ))⟩
  have h2 : MeasurePreserving (fun p : (Fin B → G) × E ↦ (reorder B ρ p.1, p.2))
      (ν.prod μ) (ν.prod μ) := by
    refine MeasurePreserving.skew_product (μb := ν) (μd := μ) hre (g := fun _ x ↦ x)
      measurable_snd ?_
    exact Filter.Eventually.of_forall (fun _ ↦ Measure.map_id)
  exact h2.comp h1

/-- **Exchangeability.** The law of the statistic vector is invariant under every permutation of
its `B+1` coordinates. -/
theorem exchangeable_of_invariant (act : G → E → E) (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g h x, act h (act g x) = act (g * h) x) (hact_meas : ∀ g, Measurable (act g))
    (μ : Measure E) [IsProbabilityMeasure μ] (hinv : ∀ g, μ.map (act g) = μ) [Nonempty G]
    (f : E → F) (hf : Measurable f) (B : ℕ) (ρ : Equiv.Perm (Fin (B+1))) :
    (((uniform (Fin B → G)).prod μ).map (vec act f B)).map (fun V ↦ V ∘ ρ) =
      ((uniform (Fin B → G)).prod μ).map (vec act f B) := by
  have hvec := vec_measurable act hact_meas f hf B
  have hρ : Measurable (fun V : Fin (B+1) → F ↦ V ∘ ρ) :=
    measurable_pi_iff.mpr (fun k ↦ measurable_pi_apply (ρ k))
  rw [Measure.map_map hρ hvec]
  have hfun : (fun V : Fin (B+1) → F ↦ V ∘ ρ) ∘ vec act f B = vec act f B ∘ realise act B ρ := by
    funext p
    simp only [Function.comp]
    exact (vec_realise act hact_one hact_mul f B ρ p).symm
  rw [hfun, ← Measure.map_map hvec (realise_measurePreserving act hact_meas μ hinv B ρ).measurable,
    (realise_measurePreserving act hact_meas μ hinv B ρ).map_eq]

/-- **The symmetric minimum-`p` rule is conservative** for the statistic vector of a transformed
sample, in the form of `WeakRankCalibration.minp_exchangeable`. -/
theorem minp_conservative_of_invariant {J : Type*} [Fintype J] [Nonempty J]
    (act : G → E → E) (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g h x, act h (act g x) = act (g * h) x) (hact_meas : ∀ g, Measurable (act g))
    (μ : Measure E) [IsProbabilityMeasure μ] (hinv : ∀ g, μ.map (act g) = μ) [Nonempty G]
    (f : E → J → ℝ) (hf : Measurable f) (B : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (((uniform (Fin B → G)).prod μ).map (vec act f B)).real
      {V | (DataDrivenRanks.rank (FiniteRankCalibration.scaleScore V) 0 : ℝ) / (B+1 : ℕ) ≤ α} ≤
        (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) := by
  haveI : IsProbabilityMeasure (((uniform (Fin B → G)).prod μ).map (vec act f B)) :=
    ⟨by rw [Measure.map_apply (vec_measurable act hact_meas f hf B) MeasurableSet.univ]; simp⟩
  exact (WeakRankCalibration.minp_exchangeable B _
    (fun ρ ↦ exchangeable_of_invariant act hact_one hact_mul hact_meas μ hinv f hf B ρ) hα0 hα1).1

end Main

end OPExchangeability
end ResidualProcesses

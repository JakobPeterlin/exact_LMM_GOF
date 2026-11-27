import EPMoment

/-! **Lemma `lem:exact-secondary-moment`, supremum case.**

The two textbook results cited by the written proof enter as named
hypotheses (cited theorems, not formalised):

* `SudakovFerniqueBM`: the Sudakov–Fernique inequality (Adler and Taylor
  2007, Section 2.2) comparing a centred Gaussian process `k ↦ ⟪v_k, ξ⟫` on a
  finite set with `k ↦ B(F_k)` for a standard Brownian motion `B` when
  `‖v_k − v_l‖² ≤ |F_k − F_l|`, `F_k ∈ [0,1]`, combined with
  `E max_{[0,1]} B = √(2/π)`: `E max_k ⟪v_k, ξ⟫ ≤ √(2/π)`;
* `GaussianPoincare`: the Gaussian Poincaré inequality for Lipschitz
  functions (Boucheron, Lugosi and Massart 2013, Theorem 3.20, extended from
  smooth to Lipschitz functions by approximation): `Var f(ξ) ≤ 1` for every
  1-Lipschitz `f`.

Formal here: square integrability of Lipschitz functions of a standard
Gaussian vector (`memLp_of_lipschitz`, from Fernique's theorem in Mathlib);
the anchor inequality `T(G) ≤ max G + max(−G)` (`supStat_le_add`); the
Lipschitz constant `max_k ‖v_k‖ ≤ 1` of `T(G)` (`supStat_lipschitz`);
the increment bound `‖n^{-1/2} R (s_k − s_l)‖² ≤ |F_k − F_l|` for monotone
weights in `[0,1]` with `F_k = n⁻¹ Σ_i s_{k,i}` (`increment_le`); and the
assembly `E T(G)² ≤ 1 + 8/π` (`sup_gaussian_moment`).  The transfer
`E T(w_z)² = d² E T(G)²` (independence of the length and the direction of
`Rξ`) and the assembled supremum case are in module `EPSupTransfer`. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace EP

open ResidualProcesses

section Gauss

variable {ι : Type*} [Fintype ι] {K : Type*} [Fintype K] [Nonempty K]

/-- **Cited theorem, not formalised** (Sudakov–Fernique inequality, Adler and
Taylor 2007, Section 2.2, with the Brownian comparison process `B(F_k)` and
`E max_{0≤v≤1} B(v) = √(2/π)`). -/
def SudakovFerniqueBM (ι K : Type*) [Fintype ι] [Fintype K] [Nonempty K] : Prop :=
  ∀ (v : K → EuclideanSpace ℝ ι) (F : K → ℝ), (∀ k, 0 ≤ F k ∧ F k ≤ 1) →
    (∀ k l, ‖v k - v l‖ ^ 2 ≤ |F k - F l|) →
    ∫ x, univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫) ∂(stdGaussian (EuclideanSpace ℝ ι)) ≤
      Real.sqrt (2 / Real.pi)

/-- **Cited theorem, not formalised** (Gaussian Poincaré inequality,
Boucheron, Lugosi and Massart 2013, Theorem 3.20, for 1-Lipschitz functions). -/
def GaussianPoincare (ι : Type*) [Fintype ι] : Prop :=
  ∀ f : EuclideanSpace ℝ ι → ℝ, LipschitzWith 1 f →
    variance f (stdGaussian (EuclideanSpace ℝ ι)) ≤ 1

/-- Lipschitz functions of a standard Gaussian vector are square integrable. -/
theorem memLp_of_lipschitz (f : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hid : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := IsGaussian.memLp_two_id
  have hn : MemLp (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    hid.norm
  have hn' : MemLp (fun x : EuclideanSpace ℝ ι ↦ (L:ℝ) * ‖x‖) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := hn.const_mul _
  have hc : MemLp (fun _ : EuclideanSpace ℝ ι ↦ |f 0|) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    memLp_const _
  have hg : MemLp (fun x : EuclideanSpace ℝ ι ↦ |f 0| + (L:ℝ) * ‖x‖) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := hc.add hn'
  have hfm : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ ι)) :=
    hf.continuous.aestronglyMeasurable
  refine MemLp.of_le hg hfm (ae_of_all _ (fun x ↦ ?_))
  have h1 := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h1
  have h2 : |f x| ≤ |f 0| + L * ‖x‖ := by
    have := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ |f 0| + L * ‖x‖)]
  exact h2

/-- The supremum statistic of the process `k ↦ ⟪v_k, x⟫`. -/
noncomputable def supStat (v : K → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  univ.sup' univ_nonempty (fun k ↦ |⟪v k, x⟫|)

theorem supStat_nonneg (v : K → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    0 ≤ supStat v x := by
  obtain ⟨k⟩ := (inferInstance : Nonempty K)
  exact (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |⟪v k, x⟫|) (Finset.mem_univ k))

/-- With an anchor `v_{k₀} = 0`, `T(G) ≤ max_k G(k) + max_k (−G(k))`. -/
theorem supStat_le_add (v : K → EuclideanSpace ℝ ι) (k₀ : K) (h0 : v k₀ = 0)
    (x : EuclideanSpace ℝ ι) :
    supStat v x ≤ univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫) +
      univ.sup' univ_nonempty (fun k ↦ ⟪-v k, x⟫) := by
  have hA : 0 ≤ univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫) :=
    le_of_eq_of_le (by rw [h0, inner_zero_left])
      (Finset.le_sup' (fun k ↦ ⟪v k, x⟫) (Finset.mem_univ k₀))
  have hB : 0 ≤ univ.sup' univ_nonempty (fun k ↦ ⟪-v k, x⟫) :=
    le_of_eq_of_le (by rw [h0, neg_zero, inner_zero_left])
      (Finset.le_sup' (fun k ↦ ⟪-v k, x⟫) (Finset.mem_univ k₀))
  unfold supStat
  apply Finset.sup'_le
  intro k _
  have h1 := Finset.le_sup' (fun k ↦ ⟪v k, x⟫) (Finset.mem_univ k)
  have h2 := Finset.le_sup' (fun k ↦ ⟪-v k, x⟫) (Finset.mem_univ k)
  simp only [inner_neg_left] at h2 hB ⊢
  rcases abs_cases ⟪v k, x⟫ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- `T(G)` is Lipschitz with constant `L` when `‖v_k‖ ≤ L` for every `k`. -/
theorem supStat_lipschitz (v : K → EuclideanSpace ℝ ι) (L : ℝ≥0) (hv : ∀ k, ‖v k‖ ≤ L) :
    LipschitzWith L (supStat v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have key : ∀ x y : EuclideanSpace ℝ ι, supStat v x ≤ supStat v y + L * ‖x - y‖ := by
    intro x y
    unfold supStat
    apply Finset.sup'_le
    intro k _
    have h1 := Finset.le_sup' (fun k ↦ |⟪v k, y⟫|) (Finset.mem_univ k)
    have h2 : |⟪v k, x⟫| ≤ |⟪v k, y⟫| + |⟪v k, x - y⟫| := by
      rw [inner_sub_right]
      have := abs_sub_abs_le_abs_sub ⟪v k, x⟫ ⟪v k, y⟫
      linarith
    have h3 : |⟪v k, x - y⟫| ≤ L * ‖x - y‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv k) (norm_nonneg _))
    linarith
  rw [abs_sub_le_iff]
  constructor
  · linarith [key x y]
  · have := key y x
    rw [norm_sub_rev] at this
    linarith

/-- The maximum of the process is Lipschitz with constant `L` as well. -/
theorem supLin_lipschitz (v : K → EuclideanSpace ℝ ι) (L : ℝ≥0) (hv : ∀ k, ‖v k‖ ≤ L) :
    LipschitzWith L (fun x ↦ univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have key : ∀ x y : EuclideanSpace ℝ ι, univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫) ≤
      univ.sup' univ_nonempty (fun k ↦ ⟪v k, y⟫) + L * ‖x - y‖ := by
    intro x y
    apply Finset.sup'_le
    intro k _
    have h1 := Finset.le_sup' (fun k ↦ ⟪v k, y⟫) (Finset.mem_univ k)
    have h3 : |⟪v k, x - y⟫| ≤ L * ‖x - y‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv k) (norm_nonneg _))
    rw [inner_sub_right] at h3
    linarith [le_abs_self (⟪v k, x⟫ - ⟪v k, y⟫)]
  rw [abs_sub_le_iff]
  constructor
  · linarith [key x y]
  · have := key y x
    rw [norm_sub_rev] at this
    linarith

/-- **The supremum case, Gaussian part**: if `‖v_k‖ ≤ 1`, some `v_{k₀} = 0`
and `‖v_k − v_l‖² ≤ |F_k − F_l|` with `F_k ∈ [0,1]`, then under the two cited
theorems `E T(G)² ≤ 1 + 8/π`. -/
theorem sup_gaussian_moment (hSF : SudakovFerniqueBM ι K) (hP : GaussianPoincare ι)
    (v : K → EuclideanSpace ℝ ι) (hv : ∀ k, ‖v k‖ ≤ 1) (k₀ : K) (h0 : v k₀ = 0)
    (F : K → ℝ) (hF : ∀ k, 0 ≤ F k ∧ F k ≤ 1) (hinc : ∀ k l, ‖v k - v l‖ ^ 2 ≤ |F k - F l|) :
    ∫ x, supStat v x ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) ≤ 1 + 8 / Real.pi := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  have hv' : ∀ k, ‖v k‖ ≤ ((1 : ℝ≥0) : ℝ) := fun k ↦ by simpa using hv k
  have hvn : ∀ k, ‖-v k‖ ≤ ((1 : ℝ≥0) : ℝ) := fun k ↦ by simpa using hv k
  have hLip := supStat_lipschitz v 1 hv'
  have hT2 : MemLp (supStat v) 2 γ := memLp_of_lipschitz _ 1 hLip
  have hA := (memLp_of_lipschitz _ 1 (supLin_lipschitz v 1 hv')).integrable (by norm_num)
  have hB := (memLp_of_lipschitz _ 1 (supLin_lipschitz (fun k ↦ -v k) 1 hvn)).integrable
    (by norm_num)
  -- the mean
  have hSF1 := hSF v F hF hinc
  have hSF2 := hSF (fun k ↦ -v k) F hF (fun k l ↦ by
    rw [show -v k - -v l = -(v k - v l) by abel, norm_neg]; exact hinc k l)
  have hmean : ∫ x, supStat v x ∂γ ≤ 2 * Real.sqrt (2 / Real.pi) := by
    calc ∫ x, supStat v x ∂γ
        ≤ ∫ x, (univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫) +
            univ.sup' univ_nonempty (fun k ↦ ⟪-v k, x⟫)) ∂γ :=
          integral_mono (hT2.integrable (by norm_num)) (hA.add hB)
            (fun x ↦ supStat_le_add v k₀ h0 x)
      _ = (∫ x, univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫) ∂γ) +
            ∫ x, univ.sup' univ_nonempty (fun k ↦ ⟪-v k, x⟫) ∂γ := integral_add hA hB
      _ ≤ _ := by linarith
  have hmean0 : 0 ≤ ∫ x, supStat v x ∂γ := integral_nonneg (supStat_nonneg v)
  -- the variance
  have hvar := hP (supStat v) hLip
  rw [variance_eq_sub hT2] at hvar
  have hsq : (∫ x, supStat v x ∂γ) ^ 2 ≤ 8 / Real.pi := by
    have h := pow_le_pow_left₀ hmean0 hmean 2
    have hpi : 0 ≤ 2 / Real.pi := by positivity
    calc _ ≤ (2 * Real.sqrt (2 / Real.pi)) ^ 2 := h
      _ = 8 / Real.pi := by rw [mul_pow, Real.sq_sqrt hpi]; ring
  have : ∫ x, supStat v x ^ 2 ∂γ = γ[supStat v ^ 2] := rfl
  rw [this]
  linarith

end Gauss

/-! ### The increment bound for monotone weights -/

section Increments

open Matrix GaussianSubspaces ProjectedLikelihood

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- **Increment bound** (the step "as in the proof of `lem:modulus`"): for
weights `s_k ∈ [0,1]^n` that are monotone in the threshold, with
`F_k = n⁻¹ Σ_i s_{k,i}`, `n⁻¹ ‖R(s_k − s_l)‖² ≤ n⁻¹ ‖s_k − s_l‖² ≤ |F_k − F_l|`. -/
theorem increment_le (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (n : ℝ) (hn : 0 < n)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (hab : (∀ i, a i ≤ b i) ∨ ∀ i, b i ≤ a i) :
    (a - b) ⬝ᵥ (noiseProjection Z X *ᵥ (a - b)) / n ≤
      |(∑ i, a i) / n - (∑ i, b i) / n| := by
  have h1 := EP.quad_le Z X (a - b)
  have h2 : (a - b) ⬝ᵥ (a - b) ≤ |∑ i, a i - ∑ i, b i| := by
    simp only [dotProduct, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    rcases hab with h | h
    · rw [abs_of_nonpos (Finset.sum_nonpos (fun i _ ↦ by linarith [h i]))]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun i _ ↦ by nlinarith [h i, ha i, hb i])
    · rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ ↦ by linarith [h i]))]
      exact Finset.sum_le_sum (fun i _ ↦ by nlinarith [h i, ha i, hb i])
  rw [← sub_div, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (h1.trans h2) hn.le

end Increments

end EP

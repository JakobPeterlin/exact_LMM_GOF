import ResidualProcesses.NonGaussianProjectedOracleBase
import ResidualProcesses.ProjectedLikelihood
import ResidualProcesses.LMMFiniteIndicators

/-! # Nested random-intercept designs for the oracle projected process

The fitted random effects are intercepts of nested grouping factors, the finest one included
(`NestedInterceptDesign`): the random-effect columns are constant within the finest groups and
span their indicators. Then the random-design residual projection is the within-group deviation
(`design_residual_eq_withinDev`), and the projection off `[Z, X]` is `withinDev − Π_W`
(`noiseProjection_mulVec_eq`), where `Π_W = withinFixedProjection Z X` is the orthogonal
projection onto the within part `col(Q^⊥ X)` of the fixed design. `Π_W` is symmetric and
idempotent and annihilates every finest-group indicator (`withinFixedProjection_group`), so its
images sum to zero over every finest group (`withinFixedProjection_group_sum`).

The true-parameter BLUP `H_S = C_S V⁻¹` annihilates the within-group deviations
(`predictor_withinDev`), hence depends on the errors only through the finest-group means and is
invariant under within-group permutations (`predictor_comp_blockPerm`).

Finally the indicator kernel of the projected process (`LMMFiniteLaws.weightedCovariance` of the
combined design with the indicator weights) is the empirical inner product of the projected
indicator vectors `withinDev w − Π_W w` (`weightedCovariance_eq_within`), and a symmetric
idempotent matrix obeys the leverage bound `|(W w)_i| ≤ √(W_ii) ‖w‖`
(`design_abs_mulVec_le_sqrt_diag`). -/

open Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace NonGaussianProjectedOracle

open GeneralProjection ProjectionGeometry

section Structure

variable {ι κ G : Type*} [Fintype κ] [DecidableEq G]

/-- **Nested random intercepts.** The random-effect columns are constant within the finest groups
(every grouping factor is nested in the finest one) and every finest-group indicator is a
combination of them (the finest factor is fitted). -/
structure NestedInterceptDesign (grp : ι → G) (Z : Matrix ι κ ℝ) : Prop where
  const : ∀ i i' c, grp i = grp i' → Z i c = Z i' c
  span : ∀ g, ∃ a : κ → ℝ, Z *ᵥ a = fun i ↦ if grp i = g then 1 else 0

end Structure

/-! ### Within-group deviations -/

section Within

set_option linter.unusedSectionVars false

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] (grp : ι → G)

/-- `x = (block means of x) + withinDev x`, coordinatewise. -/
theorem design_eq_mean_add_withinDev (x : ι → ℝ) :
    x = (fun i ↦ blockMean grp x (grp i)) + withinDev grp x := by
  funext i
  simp only [Pi.add_apply, withinDev]
  ring

/-- **Within-group deviations are self-adjoint**: `⟨w, x − Qx⟩ = ⟨w − Qw, x⟩`. -/
theorem withinDev_dot (w x : ι → ℝ) :
    ∑ i, w i * withinDev grp x i = ∑ i, withinDev grp w i * x i := by
  have key : ∑ i, w i * blockMean grp x (grp i) = ∑ i, blockMean grp w (grp i) * x i := by
    rw [← Fintype.sum_fiberwise grp (fun i ↦ w i * blockMean grp x (grp i)),
      ← Fintype.sum_fiberwise grp (fun i ↦ blockMean grp w (grp i) * x i)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have h1 : ∀ j : {i // grp i = g},
        w j * blockMean grp x (grp j) = w j * blockMean grp x g := fun j ↦ by rw [j.property]
    have h2 : ∀ j : {i // grp i = g},
        blockMean grp w (grp j) * x j = blockMean grp w g * x j := fun j ↦ by rw [j.property]
    simp only [h1, h2, ← Finset.sum_mul, ← Finset.mul_sum]
    unfold blockMean
    ring
  simp only [withinDev, mul_sub, sub_mul, Finset.sum_sub_distrib, key]

/-- Within-group deviations sum to zero over every finest group (`block_sum_withinDev`). -/
theorem withinDev_group_sum (y : ι → ℝ) (g : G) :
    ∑ j : {i // grp i = g}, withinDev grp y j = 0 :=
  block_sum_withinDev grp y g

/-- A sum over a finest group is the inner product with its indicator. -/
theorem design_group_sum_eq (f : ι → ℝ) (g : G) :
    ∑ j : {i // grp i = g}, f j = (fun i ↦ if grp i = g then (1:ℝ) else 0) ⬝ᵥ f := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i ↦ grp i = g)) (by simp) f,
    Finset.sum_filter]
  simp only [dotProduct, ite_mul, one_mul, zero_mul]

end Within

/-! ### The nested design: residual projection and within fixed-design projection -/

section Design

set_option linter.unusedSectionVars false

variable {ι κ p G : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype p] [DecidableEq p] [Fintype G] [DecidableEq G] (grp : ι → G)

/-- The random-effect design is orthogonal to the within-group deviations. -/
theorem design_transpose_withinDev {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (x : ι → ℝ) : Z.transpose *ᵥ withinDev grp x = 0 := by
  funext c
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  rw [← Fintype.sum_fiberwise grp]
  apply Finset.sum_eq_zero
  intro g _
  by_cases hne : Nonempty {i // grp i = g}
  · obtain ⟨i₀⟩ := hne
    have hz : ∀ j : {i // grp i = g}, Z j c = Z i₀ c :=
      fun j ↦ hZ.const _ _ c (j.property.trans i₀.property.symm)
    simp only [hz, ← Finset.mul_sum, block_sum_withinDev, mul_zero]
  · rw [not_nonempty_iff] at hne
    exact Finset.sum_of_isEmpty _

/-- The vector of finest-group means lies in the column space of the random-effect design. -/
theorem design_blockMean_mem_range {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (x : ι → ℝ) : ∃ a : κ → ℝ, Z *ᵥ a = fun i ↦ blockMean grp x (grp i) := by
  choose a ha using hZ.span
  refine ⟨∑ g, blockMean grp x g • a g, ?_⟩
  rw [Matrix.mulVec_sum]
  funext i
  simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, ha, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The residual projection of a nested random-intercept design is the within-group
deviation.** -/
theorem design_residual_eq_withinDev {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (x : ι → ℝ) : residualMatrix Z *ᵥ x = withinDev grp x := by
  obtain ⟨a, ha⟩ := design_blockMean_mem_range grp hZ x
  have hx : x = withinDev grp x + Z *ᵥ a := by
    rw [ha, add_comm]
    exact design_eq_mean_add_withinDev grp x
  have h1 := residual_fixed_on_orthogonal Z (withinDev grp x)
    (design_transpose_withinDev grp hZ x)
  have h2 : residualMatrix Z *ᵥ (Z *ᵥ a) = 0 := by
    rw [Matrix.mulVec_mulVec, residual_matrix_annihilates, Matrix.zero_mulVec]
  conv_lhs => rw [hx]
  rw [Matrix.mulVec_add, h1, h2, add_zero]

/-- The projection `Π_W` onto the within part `col(Q^⊥ X)` of the fixed design. -/
noncomputable def withinFixedProjection (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) : Matrix ι ι ℝ :=
  1 - residualMatrix (residualMatrix Z * X)

theorem withinFixedProjection_transpose (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    (withinFixedProjection Z X).transpose = withinFixedProjection Z X := by
  simp [withinFixedProjection, residual_matrix_symmetric]

theorem withinFixedProjection_idempotent (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    withinFixedProjection Z X * withinFixedProjection Z X = withinFixedProjection Z X := by
  simp only [withinFixedProjection, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, residual_matrix_idempotent]
  abel

/-- **`Π_W` annihilates the finest-group indicators**: they lie in `col(Z)`, which is orthogonal to
`col(Q^⊥ X)`. -/
theorem withinFixedProjection_group {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (X : Matrix ι p ℝ) (g : G) :
    withinFixedProjection Z X *ᵥ (fun i ↦ if grp i = g then 1 else 0) = 0 := by
  obtain ⟨a, ha⟩ := hZ.span g
  have horth : (residualMatrix Z * X).transpose *ᵥ (fun i ↦ if grp i = g then 1 else 0) = 0 := by
    rw [← ha, Matrix.transpose_mul, residual_matrix_symmetric, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, residual_matrix_annihilates, Matrix.mul_zero, Matrix.zero_mulVec]
  have hfix := residual_fixed_on_orthogonal (residualMatrix Z * X) _ horth
  rw [withinFixedProjection, Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]

/-- The images of `Π_W` sum to zero over every finest group. -/
theorem withinFixedProjection_group_sum {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (X : Matrix ι p ℝ) (y : ι → ℝ) (g : G) :
    ∑ j : {i // grp i = g}, (withinFixedProjection Z X *ᵥ y) j = 0 := by
  rw [design_group_sum_eq grp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    withinFixedProjection_transpose, withinFixedProjection_group grp hZ X g, zero_dotProduct]

/-- `P = Q^⊥ − Π_W`: projection off `[Z, X]` is the random-design residual minus the within
fixed-design projection (`ProjectionGeometry.sequential_projection`). -/
theorem design_noiseProjection_eq (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    ProjectedLikelihood.noiseProjection Z X = residualMatrix Z - withinFixedProjection Z X := by
  rw [ProjectedLikelihood.noiseProjection, sequential_projection, withinFixedProjection]
  abel

/-- **The projected marks** of a nested random-intercept design: `P x = withinDev x − Π_W x`. -/
theorem noiseProjection_mulVec_eq {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (X : Matrix ι p ℝ) (x : ι → ℝ) :
    ProjectedLikelihood.noiseProjection Z X *ᵥ x =
      withinDev grp x - withinFixedProjection Z X *ᵥ x := by
  rw [design_noiseProjection_eq, Matrix.sub_mulVec, design_residual_eq_withinDev grp hZ]

/-- The projection off `[Z, X]` removes the random effects. -/
theorem noiseProjection_mulVec_add_Z (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (b : κ → ℝ)
    (x : ι → ℝ) :
    ProjectedLikelihood.noiseProjection Z X *ᵥ (Z *ᵥ b + x) =
      ProjectedLikelihood.noiseProjection Z X *ᵥ x := by
  have h : ProjectedLikelihood.noiseProjection Z X * Z = 0 := (augmented_annihilates Z X).1
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec, zero_add]

/-! ### The true-parameter BLUP -/

/-- **The BLUP `H_S = C_S V⁻¹` annihilates the within-group deviations.** -/
theorem predictor_withinDev {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (x : ι → ℝ) :
    LMMOracle.predictor Z Λ ΛS *ᵥ withinDev grp x = 0 := by
  have hzt := design_transpose_withinDev grp hZ x
  have hC : ∀ Λ' : Matrix κ κ ℝ, LMMOracle.contribution Z Λ' *ᵥ withinDev grp x = 0 := by
    intro Λ'
    rw [LMMOracle.contribution, ← Matrix.mulVec_mulVec, hzt, Matrix.mulVec_zero]
  have hV : LMMOracle.relativeCovariance Z Λ *ᵥ withinDev grp x = withinDev grp x := by
    rw [LMMOracle.relativeCovariance, Matrix.add_mulVec, Matrix.one_mulVec, hC, add_zero]
  have hinv : (LMMOracle.relativeCovariance Z Λ)⁻¹ * LMMOracle.relativeCovariance Z Λ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
      (LMMOracle.relative_covariance_posDef Z Λ hΛ).isUnit)
  have hVi : (LMMOracle.relativeCovariance Z Λ)⁻¹ *ᵥ withinDev grp x = withinDev grp x := by
    conv_lhs => rw [← hV]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [LMMOracle.predictor, ← Matrix.mulVec_mulVec, hVi, hC]

/-- The BLUP depends on the errors only through the finest-group means. -/
theorem design_predictor_blockMean {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (x : ι → ℝ) :
    LMMOracle.predictor Z Λ ΛS *ᵥ x =
      LMMOracle.predictor Z Λ ΛS *ᵥ (fun i ↦ blockMean grp x (grp i)) := by
  conv_lhs => rw [design_eq_mean_add_withinDev grp x]
  rw [Matrix.mulVec_add, predictor_withinDev grp hZ Λ ΛS hΛ x, add_zero]

/-- **The true-parameter BLUP is invariant under within-group permutations of the errors.** -/
theorem predictor_comp_blockPerm {Z : Matrix ι κ ℝ} (hZ : NestedInterceptDesign grp Z)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : BlockPerm grp) (x : ι → ℝ) :
    LMMOracle.predictor Z Λ ΛS *ᵥ (x ∘ blockPerm grp σ) = LMMOracle.predictor Z Λ ΛS *ᵥ x := by
  rw [design_predictor_blockMean grp hZ Λ ΛS hΛ (x ∘ blockPerm grp σ),
    design_predictor_blockMean grp hZ Λ ΛS hΛ x]
  simp only [blockMean_comp]

end Design

/-! ### Symmetric idempotent matrices: leverages -/

section Leverage

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

/-- The diagonal of a symmetric idempotent matrix is the squared norm of its rows. -/
theorem design_diag_eq_sum_sq (W : Matrix ι ι ℝ) (hWt : W.transpose = W) (hWW : W * W = W)
    (i : ι) : W i i = ∑ j, W i j ^ 2 := by
  have h := congrFun (congrFun hWW i) i
  rw [Matrix.mul_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : W j i = W i j := congrFun (congrFun hWt i) j
  rw [hji, sq]

/-- The leverages of a symmetric idempotent matrix are nonnegative. -/
theorem design_diag_nonneg (W : Matrix ι ι ℝ) (hWt : W.transpose = W) (hWW : W * W = W)
    (i : ι) : 0 ≤ W i i := by
  rw [design_diag_eq_sum_sq W hWt hWW i]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- **Leverage bound**: `|(W w)_i| ≤ √(W_ii) ‖w‖` for a symmetric idempotent `W`. -/
theorem design_abs_mulVec_le_sqrt_diag (W : Matrix ι ι ℝ) (hWt : W.transpose = W)
    (hWW : W * W = W) (w : ι → ℝ) (i : ι) :
    |(W *ᵥ w) i| ≤ Real.sqrt (W i i) * Real.sqrt (∑ j, w j ^ 2) := by
  rw [← Real.sqrt_mul (design_diag_nonneg W hWt hWW i)]
  apply Real.abs_le_sqrt
  rw [design_diag_eq_sum_sq W hWt hWW i]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `‖W y‖² = ⟨y, W y⟩` for a symmetric idempotent `W`. -/
theorem design_sum_sq_mulVec (W : Matrix ι ι ℝ) (hWt : W.transpose = W) (hWW : W * W = W)
    (y : ι → ℝ) : ∑ i, (W *ᵥ y) i ^ 2 = ∑ i, y i * (W *ᵥ y) i := by
  have h : (W *ᵥ y) ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWt, Matrix.mulVec_mulVec, hWW,
      dotProduct_comm]
  simpa only [dotProduct, sq] using h

variable [DecidableEq ι] {κ p : Type*} [Fintype κ] [DecidableEq κ] [Fintype p] [DecidableEq p]

/-- The leverages of the within fixed-design projection are nonnegative. -/
theorem withinFixedProjection_diag_nonneg (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (i : ι) :
    0 ≤ withinFixedProjection Z X i i :=
  design_diag_nonneg _ (withinFixedProjection_transpose Z X)
    (withinFixedProjection_idempotent Z X) i

/-- Leverage bound for the within fixed-design projection: `|(Π_W w)_i| ≤ √(Π_W)_ii ‖w‖`. -/
theorem withinFixedProjection_abs_mulVec_le (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (w : ι → ℝ) (i : ι) :
    |(withinFixedProjection Z X *ᵥ w) i| ≤
      Real.sqrt (withinFixedProjection Z X i i) * Real.sqrt (∑ j, w j ^ 2) :=
  design_abs_mulVec_le_sqrt_diag _ (withinFixedProjection_transpose Z X)
    (withinFixedProjection_idempotent Z X) w i

end Leverage

/-! ### The indicator kernel of the projected process -/

section Kernel

set_option linter.unusedSectionVars false

variable {ι κ p G : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype p] [DecidableEq p] [Fintype G] [DecidableEq G]

theorem design_mul_apply_symm {τ : Type*} (A : Matrix τ ι ℝ) (R : Matrix ι ι ℝ)
    (hR : R.transpose = R) (s : τ) (i : ι) : (A * R) s i = (R *ᵥ A s) i := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hli : R l i = R i l := congrFun (congrFun hR i) l
  rw [hli, mul_comm]

/-- The weighted covariance of the combined design is the inner product of the projected
weight rows. -/
theorem design_weightedCovariance_apply {τ : Type*} (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (A : Matrix τ ι ℝ) (s v : τ) :
    LMMFiniteLaws.weightedCovariance (Matrix.fromCols Z X) A s v =
      ∑ i, (ProjectedLikelihood.noiseProjection Z X *ᵥ A s) i *
        (ProjectedLikelihood.noiseProjection Z X *ᵥ A v) i := by
  have hR : (residualMatrix (Matrix.fromCols Z X)).transpose =
      residualMatrix (Matrix.fromCols Z X) := residual_matrix_symmetric _
  rw [LMMFiniteLaws.weightedCovariance, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, design_mul_apply_symm A _ hR s i, design_mul_apply_symm A _ hR v i]
  rfl

/-- **The (O2) kernel of a nested random-intercept design**: the indicator kernel is the
empirical inner product of the projected indicator vectors `withinDev w − Π_W w`. -/
theorem weightedCovariance_eq_within {n : ℕ} {τ : Type*} (grp : Fin n → G)
    {Z : Matrix (Fin n) κ ℝ} (hZ : NestedInterceptDesign grp Z) (X : Matrix (Fin n) p ℝ)
    (u : Fin n → ℝ) (t : τ → ℝ) (s v : τ) :
    LMMFiniteLaws.weightedCovariance (Matrix.fromCols Z X)
        (LMMFiniteIndicators.indicatorWeights u t) s v =
      (n:ℝ)⁻¹ * ∑ i, (withinDev grp (fun i ↦ threshold (u i) (t s)) i -
          (withinFixedProjection Z X *ᵥ fun i ↦ threshold (u i) (t s)) i) *
        (withinDev grp (fun i ↦ threshold (u i) (t v)) i -
          (withinFixedProjection Z X *ᵥ fun i ↦ threshold (u i) (t v)) i) := by
  have hw : ∀ s' : τ, LMMFiniteIndicators.indicatorWeights u t s' =
      (Real.sqrt (n:ℝ))⁻¹ • fun i ↦ threshold (u i) (t s') := by
    intro s'
    funext l
    simp [LMMFiniteIndicators.indicatorWeights]
  rw [design_weightedCovariance_apply, hw s, hw v, Matrix.mulVec_smul, Matrix.mulVec_smul,
    noiseProjection_mulVec_eq grp hZ X, noiseProjection_mulVec_eq grp hZ X]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hn : (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [← hn]
  ring

end Kernel

end NonGaussianProjectedOracle
end ResidualProcesses

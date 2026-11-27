import EPSupTransfer

/-! An exact-design upper bound for the KS moment. Each marginal spherical
moment is explicit, so on a finite grid the trace gives an alternative
certificate for the constant in the power theorem. -/
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal
namespace EP
open ResidualProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels
variable {ι κ p K : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [Fintype K] [Nonempty K]

noncomputable def gridPoint (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (a : ℝ)
    (s ξ : ι → ℝ) := (Real.sqrt (Fintype.card ι))⁻¹ * (s ⬝ᵥ ((a /
      ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))

noncomputable def gridTrace (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (s : K → ι → ℝ) :=
  ∑ k, (s k ⬝ᵥ (noiseProjection Z X *ᵥ s k))/Fintype.card ι

theorem grid_trace_moment (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0<noiseDimension Z X)
    (s : K → ι → ℝ) (hs : ∀ k i, 0 ≤ s k i ∧ s k i ≤ 1) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ ξ, ENNReal.ofReal ((univ.sup' univ_nonempty (fun k ↦ |gridPoint Z X a (s k) ξ|))^2)
      ∂(standardNormalLaw ι)) ≤ ENNReal.ofReal (a^2/noiseDimension Z X * gridTrace Z X s) := by
  classical
  let f := fun k ξ ↦ gridPoint Z X a (s k) ξ
  have hm k : Measurable (fun ξ ↦ (f k ξ)^2) := by
    dsimp [f,gridPoint,dotProduct]; fun_prop
  have hi k : Integrable (fun ξ ↦ (f k ξ)^2) (standardNormalLaw ι) := by
    apply Integrable.of_bound (hm k).aestronglyMeasurable (a^2)
    apply ae_of_all; intro ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (point_abs_le Z X _ (hs k) a ha ξ) 2
  have rhs : ∫ ξ, ∑ k, (f k ξ)^2 ∂(standardNormalLaw ι) =
      a^2/noiseDimension Z X * gridTrace Z X s := by
    rw [integral_finsetSum _ (fun k _ ↦ hi k)]
    simp only [f,gridPoint,secondary_point_moment Z X hr,gridTrace,mul_sum]
  rw [← rhs,ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun k _ ↦ hi k))
    (ae_of_all _ (fun ξ ↦ sum_nonneg (fun k _ ↦ sq_nonneg _)))]
  apply lintegral_mono; intro ξ
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨k,_,he⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ |f k ξ|)
  change (univ.sup' univ_nonempty (fun k ↦ |f k ξ|))^2 ≤ _
  rw [he,sq_abs]
  exact single_le_sum (fun j _ ↦ sq_nonneg (f j ξ)) (mem_univ k)

theorem grid_ks_power_moment (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0<noiseDimension Z X)
    (s : K → ι → ℝ) (hs : ∀ k i, 0 ≤ s k i ∧ s k i ≤ 1) (a : ℝ) (ha : 0 ≤ a)
    (certificate : gridTrace Z X s ≤ 2) :
    (∫⁻ ξ, ENNReal.ofReal ((univ.sup' univ_nonempty (fun k ↦ |gridPoint Z X a (s k) ξ|))^2)
      ∂(standardNormalLaw ι)) ≤ ENNReal.ofReal (2*(a^2/noiseDimension Z X)) := by
  apply (grid_trace_moment Z X hr s hs a ha).trans
  rw [mul_comm (2:ℝ)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left certificate (by positivity))
end EP

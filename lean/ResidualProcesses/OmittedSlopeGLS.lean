import ResidualProcesses.OmittedSlopeGeometry
import ResidualProcesses.InvariantGLS

/-! Working GLS is exactly OLS for the original crossed-intercept fit with
[1,x] fixed effects, independently of the omitted-slope sampling covariance. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeGLS
open BalancedCrossedCounts RepeatedProfileDesign ProjectorFixedSplit
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Every feasible working covariance preserves the actual original fixed
space. Positive working covariance and full rank are derived natively. -/
theorem estimator_eq_ols (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) :
    GLSProjections.estimator (BalancedFixedSpace.design (within m rep x)) (BalancedCrossedLikelihood.covariance m rep t lam)=
      GLSProjections.estimator (BalancedFixedSpace.design (within m rep x)) 1 := by
  let X := within m rep x
  let D := BalancedFixedSpace.design X
  let C := BalancedCrossedLikelihood.covariance m rep t lam
  let Q := BalancedCrossedFixedSpectrum.blocks m rep X
  have hX r := intercept_within m rep x hx r
  have hXi := OmittedSlopeGeometry.design_injective m hm rep hrep x hx hx2 l
  obtain ⟨hs,hi,ho,hc⟩ := BalancedCrossedFixedSpectrum.block_properties m hm rep hrep l X hX
  have haction := BalancedCrossedLikelihood.covariance_actions m hm rep hrep l X hX t lam
  have hC : C.PosDef := PartitionedSpectralLikelihood.covariance_positive Q hs hi ho hc C
    (BalancedCrossedLikelihood.blockValues t lam) (BalancedCrossedLikelihood.blockValues_positive t lam ht hlam) haction
  have hCs : C.transpose=C := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  letI : Nonempty (Obs m rep) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,hrep⟩)⟩
  have hp : fixedProjection D=BalancedIncidenceProjection.constant+fixedProjection X :=
    BalancedFixedSpace.design_projection Fintype.card_pos X
      (BalancedCrossedFixedSpectrum.within_space m hm rep hrep l X hX).1
  have ha : C*fixedProjection D=
      SpectralBoundaryLikelihood.constantEigenvalue t lam • (BalancedIncidenceProjection.constant : Matrix (Obs m rep) (Obs m rep) ℝ)+t • fixedProjection X := by
    rw [hp,Matrix.mul_add]
    exact congrArg₂ (fun A B : Matrix (Obs m rep) (Obs m rep) ℝ ↦ A+B)
      (haction (Sum.inl (Sum.inl ()))) (haction (Sum.inl (Sum.inr ())))
  have hat := congrArg Matrix.transpose ha
  simp only [Matrix.transpose_mul,hCs,fixed_symmetric,Matrix.transpose_add,Matrix.transpose_smul,
    BalancedIncidenceProjection.constant_symmetric] at hat
  exact InvariantGLS.estimator_eq_ols D hXi C hC (ha.trans hat.symm)

/-- In (OS), this applies to every fitted ML/REML covariance, including
variance-component boundary points and arbitrary data dependence. -/
theorem repeated_estimator_eq_ols (m : L → ℕ) (hm : ∀ l, 0 < m l) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) :
    GLSProjections.estimator (BalancedFixedSpace.design (within m (3*s) (profile s)))
      (BalancedCrossedLikelihood.covariance m (3*s) t lam)=
      GLSProjections.estimator (BalancedFixedSpace.design (within m (3*s) (profile s))) 1 :=
  estimator_eq_ols m hm (3*s) (by omega) (profile s) (sum_profile s)
    (OmittedSlopeGeometry.repeated_energy_positive s hs) l t ht lam hlam
end OmittedSlopeGLS
end ResidualProcesses

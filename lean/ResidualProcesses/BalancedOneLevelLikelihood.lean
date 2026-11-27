import ResidualProcesses.BalancedCrossedLikelihood
import ResidualProcesses.BoundaryLikelihoodUniqueness

/-! The exact original one-level ML/REML objectives and every global
constrained optimizer, with the unequal fitted-degree offsets retained. -/

open Matrix Filter Topology
set_option autoImplicit false

namespace ResidualProcesses
namespace BalancedOneLevelLikelihood

open BalancedCrossedCounts BalancedCrossedLikelihood

variable {F : Type*} [Fintype F] [DecidableEq F]

theorem constant_value (t lam : ℝ) :
    SpectralBoundaryLikelihood.constantEigenvalue t (fun _ : Unit ↦ lam)=lam := by
  simp [SpectralBoundaryLikelihood.constantEigenvalue]

/-- The actual one-level profiled likelihood has one fitted group-mean degree
and exactly p_W fitted noise degrees in its two logarithmic coefficients. -/
theorem ml_objective (m : ℕ) (hm : 0 < m) (rep : ℕ) (hrep : 0 < rep)
    (X : Matrix (Obs (fun _ : Unit ↦ m) rep) F ℝ)
    (hX : (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m) rep) ()).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec)
    (t lam : ℝ) (ht : 0 < t) (hlam : t ≤ lam) (y : Obs (fun _ : Unit ↦ m) rep → ℝ) :
    ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X)
      (covariance (fun _ : Unit ↦ m) rep t (fun _ ↦ lam)) y=
    BoundaryLikelihood.loss (((m-1 : ℕ) : ℝ)+1) (factorEnergy _ rep X y ()) lam+
      BoundaryLikelihood.loss ((errorDegrees _ rep X : ℝ)+Fintype.card F) (errorEnergy _ rep X y) t := by
  rw [BalancedCrossedLikelihood.ml_objective _ (fun _ ↦ hm) rep hrep () X (fun _ ↦ hX)
    hXi t _ ht (fun _ ↦ hlam) y]
  simp only [constant_value,Fintype.sum_unique,BoundaryLikelihood.loss,Nat.cast_add]
  ring

/-- Complete-contrast REML retains precisely the two sampled error degrees. -/
theorem reml_objective (m : ℕ) (hm : 0 < m) (rep : ℕ) (hrep : 0 < rep)
    (X : Matrix (Obs (fun _ : Unit ↦ m) rep) F ℝ)
    (hX : (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m) rep) ()).transpose*X=0)
    (t lam : ℝ) (ht : 0 < t) (hlam : t ≤ lam) (y : Obs (fun _ : Unit ↦ m) rep → ℝ) :
    REMLProjected.contrastObjective (contrasts _ rep X)
      (covariance (fun _ : Unit ↦ m) rep t (fun _ ↦ lam)) y=
    BoundaryLikelihood.loss ((m-1 : ℕ) : ℝ) (factorEnergy _ rep X y ()) lam+
      BoundaryLikelihood.loss (errorDegrees _ rep X) (errorEnergy _ rep X y) t := by
  rw [BalancedCrossedLikelihood.reml_objective _ (fun _ ↦ hm) rep hrep () X (fun _ ↦ hX)
    t _ ht (fun _ ↦ hlam) y]
  simp only [Fintype.sum_unique,BoundaryLikelihood.loss]
  ring

/-- Every original profiled ML global fit equals the unequal-degrees pooled
optimizer. The formula is derived from actual matrix likelihood optimality. -/
theorem ml_global_optimizer (m : ℕ) (hm : 1 < m) (rep : ℕ) (hrep : 0 < rep)
    (X : Matrix (Obs (fun _ : Unit ↦ m) rep) F ℝ)
    (hX : (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m) rep) ()).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec)
    (hr : 0 < errorDegrees _ rep X)
    (t lam : ℝ) (ht : 0 < t) (hlam : t ≤ lam) (y : Obs (fun _ : Unit ↦ m) rep → ℝ)
    (hS : 0 < factorEnergy _ rep X y ()) (hT : 0 < errorEnergy _ rep X y)
    (hfit : ∀ a b, 0 < b → b ≤ a →
      ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X) (covariance _ rep t (fun _ ↦ lam)) y ≤
      ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X) (covariance _ rep b (fun _ ↦ a)) y) :
    (lam,t)=BoundaryLikelihood.estimate (((m-1 : ℕ) : ℝ)+1)
      ((errorDegrees _ rep X : ℝ)+Fintype.card F) (factorEnergy _ rep X y ()) (errorEnergy _ rep X y) := by
  have hd : (0 : ℝ)<((m-1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have he : (0 : ℝ)<errorDegrees _ rep X := by exact_mod_cast hr
  apply BoundaryLikelihoodUniqueness.estimate_unique _ _ _ _ _ _ (by positivity) (by positivity) hS hT ht hlam
  intro a b hb hab
  have hh := hfit a b hb hab
  rwa [ml_objective m (by omega) rep hrep X hX hXi t lam ht hlam y,
    ml_objective m (by omega) rep hrep X hX hXi b a hb hab y] at hh

/-- Every original REML global fit equals the corresponding pooled optimizer
with the fitted degrees deleted. -/
theorem reml_global_optimizer (m : ℕ) (hm : 1 < m) (rep : ℕ) (hrep : 0 < rep)
    (X : Matrix (Obs (fun _ : Unit ↦ m) rep) F ℝ)
    (hX : (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m) rep) ()).transpose*X=0)
    (hr : 0 < errorDegrees _ rep X)
    (t lam : ℝ) (ht : 0 < t) (hlam : t ≤ lam) (y : Obs (fun _ : Unit ↦ m) rep → ℝ)
    (hS : 0 < factorEnergy _ rep X y ()) (hT : 0 < errorEnergy _ rep X y)
    (hfit : ∀ a b, 0 < b → b ≤ a →
      REMLProjected.contrastObjective (contrasts _ rep X) (covariance _ rep t (fun _ ↦ lam)) y ≤
      REMLProjected.contrastObjective (contrasts _ rep X) (covariance _ rep b (fun _ ↦ a)) y) :
    (lam,t)=BoundaryLikelihood.estimate ((m-1 : ℕ) : ℝ)
      (errorDegrees _ rep X) (factorEnergy _ rep X y ()) (errorEnergy _ rep X y) := by
  have hd : (0 : ℝ)<((m-1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have he : (0 : ℝ)<errorDegrees _ rep X := by exact_mod_cast hr
  apply BoundaryLikelihoodUniqueness.estimate_unique _ _ _ _ _ _ hd he hS hT ht hlam
  intro a b hb hab
  have hh := hfit a b hb hab
  rwa [reml_objective m (by omega) rep hrep X hX t lam ht hlam y,
    reml_objective m (by omega) rep hrep X hX b a hb hab y] at hh


/-- Original observation and residual degrees for one balanced level. -/
theorem error_degrees_identity (m : ℕ) (hm : 0 < m) (rep : ℕ) (hrep : 0 < rep)
    (X : Matrix (Obs (fun _ : Unit ↦ m) rep) F ℝ)
    (hX : (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m) rep) ()).transpose*X=0)
    (hXi : Function.Injective (BalancedFixedSpace.design X).mulVec) :
    errorDegrees _ rep X+Fintype.card F+m=m*rep := by
  have hh := BalancedCrossedFixedSpectrum.error_dimension (fun _ : Unit ↦ m) (fun _ ↦ hm) rep hrep () X (fun _ ↦ hX) hXi
  have hn : Fintype.card (Obs (fun _ : Unit ↦ m) rep)=m*rep := by
    simp [Obs,Fintype.card_pi]
  simp only [hn,Fintype.sum_unique] at hh
  change errorDegrees _ rep X+Fintype.card F+1+(m-1)=m*rep at hh
  omega

/-- Increasing group count supplies increasing factor degrees. -/
theorem factor_degrees_growth (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ m n-1) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [(Filter.tendsto_atTop.1 hm) (b+1)] with n hn
  omega

/-- At least two observations per group force the actual remaining error
degrees to diverge, after fitting the fixed number of within columns. -/
theorem error_degrees_growth (m rep : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hrep : ∀ n, 2 ≤ rep n)
    (hmlim : Tendsto m atTop atTop)
    (X : (n : ℕ) → Matrix (Obs (fun _ : Unit ↦ m n) (rep n)) F ℝ)
    (hX : ∀ n, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m n) (rep n)) ()).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec) :
    Tendsto (fun n ↦ errorDegrees _ (rep n) (X n)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [(Filter.tendsto_atTop.1 hmlim) (b+Fintype.card F)] with n hn
  have hh := error_degrees_identity (m n) (hm n) (rep n) (by have := hrep n; omega) (X n) (hX n) (hXi n)
  have he := Nat.mul_le_mul_left (m n) (hrep n)
  omega

end BalancedOneLevelLikelihood
end ResidualProcesses

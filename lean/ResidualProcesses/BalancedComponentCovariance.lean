import ResidualProcesses.BalancedStackedIncidence

/-! Original component variances and standardized fitted random-effect
covariance on the native stacked intercept columns. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace BalancedComponentCovariance
open BalancedCrossedCounts BalancedStackedIncidence BalancedCrossedSpectrum BalancedIncidenceProjection
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def componentMatrix (m : L → ℕ) (v : L → ℝ) :
    Matrix ((r : L) × Fin (m r)) ((r : L) × Fin (m r)) ℝ := Matrix.diagonal (fun j ↦ v j.1)

theorem positive (m : L → ℕ) (v : L → ℝ) (hv : ∀ r, 0 ≤ v r) : (componentMatrix m v).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr (fun j ↦ hv j.1)

/-- The stacked native covariance is exactly the sum of original factor
incidence covariances; it is not a covariance on artificial columns. -/
theorem contribution (m : L → ℕ) (rep : ℕ) (v : L → ℝ) :
    design m rep*componentMatrix m v*(design m rep).transpose=
      ∑ r, v r • (incidence (groups m rep) r*(incidence (groups m rep) r).transpose) := by
  have he i j : (design m rep*componentMatrix m v) i j=design m rep i j*v j.1 := by
    rw [componentMatrix,Matrix.mul_diagonal]
  ext i j
  change (∑ k, (design m rep*componentMatrix m v) i k*design m rep j k)=_
  simp only [he,Fintype.sum_sigma,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change incidence (groups m rep) r i a*v r*incidence (groups m rep) r j a=
    v r*(incidence (groups m rep) r i a*incidence (groups m rep) r j a)
  ring

noncomputable def relativeComponents (m : L → ℕ) (rep : ℕ) (t : ℝ) (lam : L → ℝ) :=
  componentMatrix m (fun r ↦ BalancedCrossedLikelihood.variances m rep t lam r/t)

/-- Every feasible spectral fit gives nonnegative native relative random-
effect covariance, including zero fitted components. -/
theorem relative_positive (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) :
    (relativeComponents m rep t lam).PosSemidef :=
  positive m _ (fun r ↦ div_nonneg (BalancedCrossedLikelihood.variances_nonnegative m hm rep hrep t lam hlam r) ht.le)

/-- The covariance used by the native O diagnostic is precisely the
working fitted observation covariance divided by its fitted noise scale. -/
theorem relative_covariance (m : L → ℕ) (rep : ℕ) (t : ℝ) (ht : t≠0) (lam : L → ℝ) :
    t • LMMOracle.relativeCovariance (design m rep) (relativeComponents m rep t lam)=
      BalancedCrossedLikelihood.covariance m rep t lam := by
  rw [LMMOracle.relativeCovariance,LMMOracle.contribution,relativeComponents,contribution,
    smul_add,Finset.smul_sum,BalancedCrossedLikelihood.covariance,BalancedIncidenceProjection.covariance]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [smul_smul,mul_div_cancel₀ _ ht]
end BalancedComponentCovariance
end ResidualProcesses

import ResidualProcesses.BalancedCrossedLogPenalty

/-! A moving feasible noise candidate has no larger relative log cost
than its fixed lower noise bound. This supplies the actual ML/REML
log-determinant remainder under omitted slopes. -/
open Matrix Filter Topology Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace MovingCrossedCandidate
open BalancedCrossedCounts BalancedCrossedNoiseComparison
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Adding a nonnegative component above a larger positive noise floor
only decreases its relative log determinant. -/
theorem log_ratio_bounds (t v a : ℝ) (ht : 0 < t) (hv : t ≤ v) (ha : 0 ≤ a) :
    0 ≤ Real.log ((v+a)/v) ∧ Real.log ((v+a)/v) ≤ Real.log ((t+a)/t) := by
  have hp := ht.trans_le hv
  have hr : 1 ≤ (v+a)/v := (le_div_iff₀ hp).mpr (by linarith)
  refine ⟨Real.log_nonneg hr,Real.log_le_log (zero_lt_one.trans_le hr) ?_⟩
  rw [add_div,add_div,div_self hp.ne',div_self ht.ne']
  linarith [div_le_div_of_nonneg_left ha ht hv]

/-- Both the coupled ML constant eigenvalue and every intercept-factor
term obey the same bound; REML simply omits the constant term. -/
theorem log_penalty_bounds (m : L → ℕ) (t v : ℝ) (ht : 0 < t) (hv : t ≤ v)
    (a : L → ℝ) (ha : ∀ l, 0 ≤ a l) (restricted : Bool) :
    0 ≤ logPenalty restricted m v (fun l ↦ v+a l) ∧
      logPenalty restricted m v (fun l ↦ v+a l) ≤ logPenalty restricted m t (fun l ↦ t+a l) := by
  have hsum0 : 0 ≤ ∑ l, (((m l-1 : ℕ) : ℝ)*Real.log ((v+a l)/v)) :=
    Finset.sum_nonneg (fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_ratio_bounds t v (a l) ht hv (ha l)).1)
  have hsum : (∑ l, (((m l-1 : ℕ) : ℝ)*Real.log ((v+a l)/v))) ≤
      ∑ l, (((m l-1 : ℕ) : ℝ)*Real.log ((t+a l)/t)) :=
    Finset.sum_le_sum (fun l _ ↦ mul_le_mul_of_nonneg_left
      (log_ratio_bounds t v (a l) ht hv (ha l)).2 (Nat.cast_nonneg _))
  have hconst := log_ratio_bounds t v (∑ l, a l) ht hv (Finset.sum_nonneg (fun l _ ↦ ha l))
  cases restricted
  · simp only [logPenalty,Bool.false_eq_true,ite_false,SpectralBoundaryLikelihood.constantEigenvalue,add_sub_cancel_left]
    exact ⟨add_nonneg hsum0 hconst.1,add_le_add hsum hconst.2⟩
  · simpa only [logPenalty,ite_true,add_zero] using And.intro hsum0 hsum

/-- The moving candidate's actual ML/REML penalty vanishes per likelihood
degree under the original bounded intercept variances and complete crossing. -/
theorem penalty_zero {F : Type*} [Fintype F] [DecidableEq F] [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (rep : ℕ → ℕ) (hrep : ∀ n, 0 < rep n)
    (hmlim : ∀ l, Tendsto (fun n ↦ m n l) atTop atTop) (l₀ : L)
    (X : (n : ℕ) → Matrix (Obs (m n) (rep n)) F ℝ)
    (hX : ∀ n l, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (m n) (rep n)) l).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec)
    (t K : ℝ) (ht : 0 < t) (hK : 0 < K) (v : ℕ → ℝ) (hv : ∀ n, t ≤ v n)
    (u : ℕ → L → ℝ) (hu : ∀ n l, 0 ≤ u n l) (hupper : ∀ n l, u n l ≤ K) (restricted : Bool) :
    Tendsto (fun n ↦ logPenalty restricted (m n) (v n)
      (fun l ↦ v n+groupSize (m n) (rep n) l*u n l)/
      (degrees restricted (m n) (rep n) (X n) : ℝ)) atTop (𝓝 0) := by
  have hbase := BalancedCrossedLogPenalty.likelihood_penalty_zero m hm rep hrep hmlim l₀ X hX hXi
    t K ht hK (fun n l ↦ t+groupSize (m n) (rep n) l*u n l)
    (fun n l ↦ le_add_of_nonneg_right (mul_nonneg (group_size_positive (m n) (hm n) (rep n) (hrep n) l).le (hu n l)))
    (fun n l ↦ by
      have hh := mul_le_mul_of_nonneg_left (hupper n l) (group_size_positive (m n) (hm n) (rep n) (hrep n) l).le
      nlinarith) restricted
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase
  · intro n
    exact div_nonneg (log_penalty_bounds (m n) t (v n) ht (hv n) _
      (fun l ↦ mul_nonneg (group_size_positive (m n) (hm n) (rep n) (hrep n) l).le (hu n l)) restricted).1 (Nat.cast_nonneg _)
  · intro n
    exact div_le_div_of_nonneg_right (log_penalty_bounds (m n) t (v n) ht (hv n) _
      (fun l ↦ mul_nonneg (group_size_positive (m n) (hm n) (rep n) (hrep n) l).le (hu n l)) restricted).2 (Nat.cast_nonneg _)
end MovingCrossedCandidate
end ResidualProcesses

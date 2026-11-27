import ResidualProcesses.BalancedOneLevelLikelihood
import ResidualProcesses.BalancedCrossedSampling
import ResidualProcesses.PooledGlobalConsistency
import ResidualProcesses.MLPrediction
import ResidualProcesses.SpectralRelativeCovariance

/-! Original balanced one-level ML/REML noise and eigenvalue consistency,
including true or fitted zero components and growing group size. The original
objective, Gaussian score laws and pooled optimizer are derived. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ResidualProcesses
namespace BalancedOneLevelConsistency

open BalancedCrossedCounts BalancedCrossedLikelihood BalancedCrossedFixedSpectrum
  GaussianEigenspaceSampling OrthogonalBlockBasis GaussianMatrixTransforms
  PredictionMatrices LikelihoodPrediction

variable {F : Type*} [Fintype F] [DecidableEq F]

noncomputable def objective (restricted : Bool) (m rep : ℕ)
    (X : Matrix (Obs (fun _ : Unit ↦ m) rep) F ℝ)
    (t lam : ℝ) (y : Obs (fun _ : Unit ↦ m) rep → ℝ) : ℝ :=
  if restricted then REMLProjected.contrastObjective (contrasts _ rep X)
      (covariance _ rep t (fun _ ↦ lam)) y
  else ProjectedLikelihood.profiledObjective (BalancedFixedSpace.design X)
      (covariance _ rep t (fun _ ↦ lam)) y

/-- Primitive original Gaussian response sampling and global actual matrix
ML/REML fitting imply both relative limits. The positive finite error-degree
condition is eventually guaranteed by the proved degree-growth result. -/
theorem actual_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m rep : ℕ → ℕ) (hm : ∀ n, 1 < m n) (hrep : ∀ n, 2 ≤ rep n)
    (hmlim : Tendsto m atTop atTop)
    (X : (n : ℕ) → Matrix (Obs (fun _ : Unit ↦ m n) (rep n)) F ℝ)
    (hX : ∀ n, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m n) (rep n)) ()).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec)
    (hr : ∀ n, 0 < errorDegrees _ (rep n) (X n))
    (t₀ : ℝ) (ht₀ : 0 < t₀) (lam₀ : ℕ → ℝ) (hlam₀ : ∀ n, t₀ ≤ lam₀ n)
    (R : (n : ℕ) → Ω → Obs (fun _ : Unit ↦ m n) (rep n) → ℝ)
    (hmR : ∀ n, Measurable (R n)) (hR : ∀ n, HasGaussianLaw (R n) (P n))
    (hmean : ∀ n i, (∫ ω, R n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (R n) (P n)=covariance _ (rep n) t₀ (fun _ ↦ lam₀ n))
    (beta : ℕ → Unit ⊕ F → ℝ) (fitL fitt : ℕ → Ω → ℝ)
    (ht : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      objective restricted (m n) (rep n) (X n) (fitt n ω) (fitL n ω)
        (BalancedFixedSpace.design (X n) *ᵥ beta n+R n ω) ≤
      objective restricted (m n) (rep n) (X n) b a
        (BalancedFixedSpace.design (X n) *ᵥ beta n+R n ω)) :
    Converges P (fun n ω ↦ fitL n ω/lam₀ n) 1 ∧ Converges P (fun n ω ↦ fitt n ω/t₀) 1 := by
  let Q := fun n ↦ blocks (fun _ : Unit ↦ m n) (rep n) (X n) (Sum.inr (Sum.inl ()))
  let T := fun n ↦ blocks (fun _ : Unit ↦ m n) (rep n) (X n) (Sum.inr (Sum.inr ()))
  let d := fun n ↦ dimension (Q n)
  let e := fun n ↦ errorDegrees _ (rep n) (X n)
  have hmp n : 0 < m n := by have := hm n; omega
  have hrp n : 0 < rep n := by have := hrep n; omega
  have hdEq n : d n=m n-1 := factor_dimension _ (fun _ ↦ hmp n) (rep n) (hrp n) (X n) ()
  have hd n : 0 < d n := by rw [hdEq]; exact Nat.sub_pos_of_lt (hm n)
  have hdl : Tendsto d atTop atTop := by
    have heq : d=(fun n ↦ m n-1) := funext hdEq
    rw [heq]
    exact BalancedOneLevelLikelihood.factor_degrees_growth m hmlim
  have hel : Tendsto e atTop atTop :=
    BalancedOneLevelLikelihood.error_degrees_growth m rep hmp hrep hmlim X hX hXi
  let ξ := fun n ω ↦ standardized (Q n) (lam₀ n) *ᵥ R n ω
  let ε := fun n ω ↦ standardized (T n) t₀ *ᵥ R n ω
  have hsample n j := BalancedCrossedSampling.residual_block_sampling (P n) _ (fun _ ↦ hmp n) (rep n) (hrp n)
    () (X n) (fun _ ↦ hX n) t₀ (fun _ ↦ lam₀ n) ht₀ (fun _ ↦ hlam₀ n)
    (R n) (hmR n) (hR n) (hmean n) (hcov n) (beta n) j
  have hξ n : IdentDistrib (ξ n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))) :=
    (hsample n (Sum.inl ())).1
  have hε n : IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (e n))) :=
    (hsample n (Sum.inr ())).1
  apply PooledGlobalConsistency.global_consistency P d e hd hr hdl hel
    (if restricted then 0 else 1) (if restricted then 0 else Fintype.card F)
    t₀ ht₀ lam₀ hlam₀ ξ ε hξ hε fitL fitt ht hfeasible
  intro n
  filter_upwards [hfit n] with ω hω
  intro a b hb hab
  have hh := hω a b hb hab
  have hS : factorEnergy _ (rep n) (X n) (BalancedFixedSpace.design (X n) *ᵥ beta n+R n ω) ()=
      lam₀ n*sqNorm (ξ n ω) := (hsample n (Sum.inl ())).2 ω
  have hT : errorEnergy _ (rep n) (X n) (BalancedFixedSpace.design (X n) *ᵥ beta n+R n ω)=
      t₀*sqNorm (ε n ω) := (hsample n (Sum.inr ())).2 ω
  cases restricted
  · simp only [objective,Bool.false_eq_true,ite_false] at hh ⊢
    rw [BalancedOneLevelLikelihood.ml_objective (m n) (hmp n) (rep n) (hrp n) (X n) (hX n) (hXi n)
      (fitt n ω) (fitL n ω) (ht n ω) (hfeasible n ω),
      BalancedOneLevelLikelihood.ml_objective (m n) (hmp n) (rep n) (hrp n) (X n) (hX n) (hXi n)
      b a hb hab,hS,hT,← hdEq n] at hh
    convert hh using 1 <;> simp only [e,Nat.cast_one] <;> rfl
  · simp only [objective,ite_true] at hh ⊢
    rw [BalancedOneLevelLikelihood.reml_objective (m n) (hmp n) (rep n) (hrp n) (X n) (hX n)
      (fitt n ω) (fitL n ω) (ht n ω) (hfeasible n ω),
      BalancedOneLevelLikelihood.reml_objective (m n) (hmp n) (rep n) (hrp n) (X n) (hX n)
      b a hb hab,hS,hT,← hdEq n] at hh
    convert hh using 1 <;> simp only [e,Nat.cast_zero,add_zero] <;> rfl

/-- The finite pure-error and factor-degree restrictions are eventually automatic
from growing group counts; neither is an additional asymptotic assumption. -/
theorem consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m rep : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hrep : ∀ n, 2 ≤ rep n)
    (hmlim : Tendsto m atTop atTop)
    (X : (n : ℕ) → Matrix (Obs (fun _ : Unit ↦ m n) (rep n)) F ℝ)
    (hX : ∀ n, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m n) (rep n)) ()).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (lam₀ : ℕ → ℝ) (hlam₀ : ∀ n, t₀ ≤ lam₀ n)
    (R : (n : ℕ) → Ω → Obs (fun _ : Unit ↦ m n) (rep n) → ℝ)
    (hmR : ∀ n, Measurable (R n)) (hR : ∀ n, HasGaussianLaw (R n) (P n))
    (hmean : ∀ n i, (∫ ω, R n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (R n) (P n)=covariance _ (rep n) t₀ (fun _ ↦ lam₀ n))
    (beta : ℕ → Unit ⊕ F → ℝ) (fitL fitt : ℕ → Ω → ℝ)
    (ht : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      objective restricted (m n) (rep n) (X n) (fitt n ω) (fitL n ω)
        (BalancedFixedSpace.design (X n) *ᵥ beta n+R n ω) ≤
      objective restricted (m n) (rep n) (X n) b a
        (BalancedFixedSpace.design (X n) *ᵥ beta n+R n ω)) :
    Converges P (fun n ω ↦ fitL n ω/lam₀ n) 1 ∧ Converges P (fun n ω ↦ fitt n ω/t₀) 1 := by
  have hel := BalancedOneLevelLikelihood.error_degrees_growth m rep hm hrep hmlim X hX hXi
  have hev : ∀ᶠ n in atTop, 1 < m n ∧ 0 < errorDegrees _ (rep n) (X n) := by
    filter_upwards [(Filter.tendsto_atTop.1 hmlim) 2,(Filter.tendsto_atTop.1 hel) 1] with n hn he
    omega
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hev
  have hh := actual_consistency (fun n ↦ P (n+N)) (fun n ↦ m (n+N)) (fun n ↦ rep (n+N))
    (fun n ↦ (hN (n+N) (by omega)).1) (fun n ↦ hrep (n+N))
    (hmlim.comp (tendsto_add_atTop_nat N)) (fun n ↦ X (n+N))
    (fun n ↦ hX (n+N)) (fun n ↦ hXi (n+N)) (fun n ↦ (hN (n+N) (by omega)).2)
    t₀ ht₀ (fun n ↦ lam₀ (n+N)) (fun n ↦ hlam₀ (n+N))
    (fun n ↦ R (n+N)) (fun n ↦ hmR (n+N)) (fun n ↦ hR (n+N))
    (fun n ↦ hmean (n+N)) (fun n ↦ hcov (n+N)) (fun n ↦ beta (n+N))
    (fun n ↦ fitL (n+N)) (fun n ↦ fitt (n+N)) (fun n ↦ ht (n+N))
    (fun n ↦ hfeasible (n+N)) restricted (fun n ↦ hfit (n+N))
  exact ⟨(MLPrediction.small_shift_iff P _ N).mp hh.1,(MLPrediction.small_shift_iff P _ N).mp hh.2⟩

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Every actual original one-level ML/REML global fit has vanishing whole
relative covariance error. Zero components and growing group sizes are allowed;
no variance consistency, projected score law or positive finite residual degree
is assumed. This establishes the one-level covariance assertion, not F calibration. -/
theorem relative_covariance_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m rep : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hrep : ∀ n, 2 ≤ rep n)
    (hmlim : Tendsto m atTop atTop)
    (X : (n : ℕ) → Matrix (Obs (fun _ : Unit ↦ m n) (rep n)) F ℝ)
    (hX : ∀ n, (BalancedIncidenceProjection.incidence (BalancedCrossedSpectrum.groups (fun _ : Unit ↦ m n) (rep n)) ()).transpose*X n=0)
    (hXi : ∀ n, Function.Injective (BalancedFixedSpace.design (X n)).mulVec)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (lam₀ : ℕ → ℝ) (hlam₀ : ∀ n, t₀ ≤ lam₀ n)
    (R : (n : ℕ) → Ω → Obs (fun _ : Unit ↦ m n) (rep n) → ℝ)
    (hmR : ∀ n, Measurable (R n)) (hR : ∀ n, HasGaussianLaw (R n) (P n))
    (hmean : ∀ n i, (∫ ω, R n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (R n) (P n)=covariance _ (rep n) t₀ (fun _ ↦ lam₀ n))
    (beta : ℕ → Unit ⊕ F → ℝ) (fitL fitt : ℕ → Ω → ℝ)
    (ht : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      objective restricted (m n) (rep n) (X n) (fitt n ω) (fitL n ω)
        (BalancedFixedSpace.design (X n) *ᵥ beta n+R n ω) ≤
      objective restricted (m n) (rep n) (X n) b a
        (BalancedFixedSpace.design (X n) *ᵥ beta n+R n ω)) :
    let C₀ := fun n ↦ covariance (fun _ : Unit ↦ m n) (rep n) t₀ (fun _ ↦ lam₀ n)
    let Cfit := fun n ω ↦ covariance (fun _ : Unit ↦ m n) (rep n) (fitt n ω) (fun _ ↦ fitL n ω)
    StochasticBounds.Small P (fun n ω ↦ ‖(CFC.sqrt (C₀ n))⁻¹*(Cfit n ω-C₀ n)*(CFC.sqrt (C₀ n))⁻¹‖) := by
  have hcons := consistency P m rep hm hrep hmlim X hX hXi t₀ ht₀ lam₀ hlam₀ R hmR hR hmean hcov
    beta fitL fitt ht hfeasible restricted hfit
  let Q := fun n ↦ blocks (fun _ : Unit ↦ m n) (rep n) (X n)
  let a := fun n ↦ blockValues t₀ (fun _ : Unit ↦ lam₀ n)
  let b := fun n ω ↦ blockValues (fitt n ω) (fun _ : Unit ↦ fitL n ω)
  have hrp n : 0 < rep n := by have := hrep n; omega
  have hprop n := block_properties _ (fun _ ↦ hm n) (rep n) (hrp n) () (X n) (fun _ ↦ hX n)
  have ha n j : 0 < a n j := blockValues_positive t₀ _ ht₀ (fun _ ↦ hlam₀ n) j
  have hlim j : Converges P (fun n ω ↦ b n ω j/a n j) 1 := by
    rcases j with (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)
    · simpa only [a,b,blockValues,Sum.elim_inl,BalancedOneLevelLikelihood.constant_value] using hcons.1
    · exact hcons.2
    · exact hcons.1
    · exact hcons.2
  have hc₀ n : covariance (fun _ : Unit ↦ m n) (rep n) t₀ (fun _ ↦ lam₀ n)=SpectralRelativeCovariance.spectral (Q n) (a n) :=
    SpectralRelativeCovariance.covariance_sum _ (hprop n).2.2.2 _ _
      (BalancedCrossedLikelihood.covariance_actions _ (fun _ ↦ hm n) (rep n) (hrp n) () (X n) (fun _ ↦ hX n) t₀ _)
  have hcf n ω : covariance (fun _ : Unit ↦ m n) (rep n) (fitt n ω) (fun _ ↦ fitL n ω)=SpectralRelativeCovariance.spectral (Q n) (b n ω) :=
    SpectralRelativeCovariance.covariance_sum _ (hprop n).2.2.2 _ _
      (BalancedCrossedLikelihood.covariance_actions _ (fun _ ↦ hm n) (rep n) (hrp n) () (X n) (fun _ ↦ hX n) (fitt n ω) _)
  have hh := SpectralRelativeCovariance.relative_convergence P
    (fun n ↦ Obs (fun _ : Unit ↦ m n) (rep n)) Q (fun n ↦ (hprop n).1)
    (fun n ↦ (hprop n).2.1) (fun n ↦ (hprop n).2.2.1) (fun n ↦ (hprop n).2.2.2) a b ha hlim
  simpa only [hc₀,hcf] using hh

end BalancedOneLevelConsistency
end ResidualProcesses

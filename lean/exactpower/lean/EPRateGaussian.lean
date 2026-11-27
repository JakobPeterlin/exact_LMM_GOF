import EPRateJoint
import ResidualProcesses.TiedIndicatorStatistics
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! **Theorem `thm:power` (consistency for Gaussian draws), composed.**

The Lean counterparts of Theorem `thm:power` are separate theorems: the
growth of the primary statistic (`Consistency.primary_statistic_diverges`),
the vanishing of the conditional `p`-value for the four concrete processes
(`Consistency.consistency_projected_indicator`, `…_whitened_indicator`,
`…_projected_smooth`, `…_whitened_smooth`) and for the implemented grid
statistic at a finite scale (`FittedGridConsistency.grid_consistency_*`),
and the Monte Carlo conclusions `Consistency.mc_pvalue_rejects`,
`FittedGridConsistency.grid_mc_pvalue_rejects`, which take the conditional
`p`-value statement as hypothesis `hp`.  They also take (P0) in the form
`Bounded (fun _ ↦ P) Ahat` (the fitted coefficient paths are `O_p(1)` in
supremum norm).  This module

* proves that the printed operator-norm form of (P0),
  `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)` (`opNorm` is the `ℓ²` operator norm),
  implies that hypothesis, for indicator and for smooth weights
  (`p0_indicator`, `p0_smooth`; the bound `coef_bound` is the display
  `sup_t ‖Â(t)‖ ≤ σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op` of the proof);
* proves `hatt` of `primary_grid_statistic_diverges_of_attained` for an
  indicator path on the grid of fitted ordering values
  (`indicator_norm_le_grid`, from the tie-block representatives of Lemma
  `lem:implemented-indicator`, module `TiedIndicatorStatistics`);
* states Theorem `thm:power` for each process with the printed hypotheses
  ((S0), (P0) in operator-norm form, (S1), `n → ∞`, (P1)–(P3), and (P1-G)
  for the grid statistic at a finite scale) and the printed conclusions:
  the primary statistic exceeds `(c/2)√n` with probability tending to one,
  the secondary statistic is conditionally tight (`O_p` form), the
  conditional `p`-value tends to zero in probability, and
  `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B` and
  `α(B+1) ≥ 1`, under the joint law `P ⊗ N(0, I)^{⊗B}`
  (`RateJoint.joint_tendsto_one`; the rejection event is assumed measurable
  in the product, hypothesis `hE`, as in module `EPRateJoint`).
  The grid statistic `K_n` at `λ = ∞` needs no (P1-G): the primary path is
  the indicator path of the fitted ordering (`hWhat`) and the grid is the
  set of fitted ordering values (`hgrid`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal BigOperators MatrixOrder

namespace EP
namespace RateGaussian

open ResidualProcesses BoundedProcesses PrimaryCorrection SecondaryProcesses StochasticBounds
open Consistency FittedGridConsistency
open LMMOracle GeneralProjection LMMWhitening LMMGlobalOracle RandomLMMKernels SmoothWeights

/-! ### (P0): the printed operator-norm form -/

section P0

open scoped Matrix.Norms.L2Operator in
/-- The `ℓ²` operator norm `‖A‖_op` of a real matrix. -/
noncomputable def opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ := ‖A‖

open scoped Matrix.Norms.L2Operator in
theorem opNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ opNorm A := by
  unfold opNorm
  exact norm_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- A column has Euclidean norm at most the operator norm. -/
theorem col_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) : ∑ i, A i j ^ 2 ≤ opNorm A ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j (1:ℝ))
  have h1 : ‖EuclideanSpace.single j (1:ℝ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.real_norm_sq_eq] at hsq
  refine le_of_eq_of_le ?_ hsq
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp

/-- **The display of the proof of Theorem `thm:power`**:
`sup_t ‖Â(t)‖ ≤ σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op`, for coefficient paths
`Â_j(s) = n^{-1/2} Σ_i v_i(s) (σ√n)⁻¹ A_{ij}` with weights in `[0,1]`
(here in the supremum norm over `j` and `s`). -/
theorem coef_bound {n : ℕ} {I q : Type*} [Fintype q] [DecidableEq q] (A : Matrix (Fin n) q ℝ)
    (σ : ℝ) (f : q → BoundedPath I) (v : I → Fin n → ℝ) (hv : ∀ s i, 0 ≤ v s i ∧ v s i ≤ 1)
    (hf : ∀ j s, f j s = (Real.sqrt n)⁻¹ *
      ∑ i, v s i * ((σ * Real.sqrt n)⁻¹ • (fun i ↦ A i j)) i) :
    ‖f‖ ≤ ‖σ⁻¹ * (Real.sqrt n)⁻¹ * opNorm A‖ := by
  have hK : 0 ≤ ‖σ⁻¹ * (Real.sqrt n)⁻¹ * opNorm A‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg hK).mpr (fun j ↦ ?_)
  refine lp.norm_le_of_forall_le hK (fun s ↦ ?_)
  rw [Real.norm_eq_abs, hf j s, Real.norm_eq_abs]
  have hS : (∑ i, v s i * A i j) ^ 2 ≤ (n:ℝ) * opNorm A ^ 2 := by
    calc (∑ i, v s i * A i j) ^ 2 ≤ (∑ i, v s i ^ 2) * ∑ i, A i j ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (n:ℝ) * opNorm A ^ 2 := by
          apply mul_le_mul _ (col_sq_le A j) (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _))
            (Nat.cast_nonneg n)
          calc ∑ i, v s i ^ 2 ≤ ∑ _i : Fin n, (1:ℝ) :=
                Finset.sum_le_sum (fun i _ ↦ by nlinarith [hv s i])
            _ = n := by simp
  have hT : |(Real.sqrt n)⁻¹ * ∑ i, v s i * A i j| ≤ opNorm A := by
    have h2 : ((Real.sqrt n)⁻¹ * ∑ i, v s i * A i j) ^ 2 ≤ opNorm A ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rcases (Nat.cast_nonneg n : (0:ℝ) ≤ n).eq_or_lt with h0 | hpos
      · rw [← h0, _root_.inv_zero, zero_mul]
        exact sq_nonneg _
      · rw [inv_mul_le_iff₀ hpos]
        exact hS
    have := sq_le_sq.mp h2
    rwa [abs_of_nonneg (opNorm_nonneg A)] at this
  have hx : (Real.sqrt n)⁻¹ * ∑ i, v s i * ((σ * Real.sqrt n)⁻¹ • (fun i ↦ A i j)) i =
      (σ⁻¹ * (Real.sqrt n)⁻¹) * ((Real.sqrt n)⁻¹ * ∑ i, v s i * A i j) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [hx, abs_mul, abs_mul (σ⁻¹ * (Real.sqrt n)⁻¹), abs_of_nonneg (opNorm_nonneg A)]
  exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)

/-- Stochastic boundedness transfers along a pointwise norm bound. -/
theorem bounded_of_norm_le {Ω E F : Type*} [MeasurableSpace Ω] [Norm E] [Norm F]
    (P : Measure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → F) (hle : ∀ m ω, ‖X m ω‖ ≤ ‖Y m ω‖)
    (hY : Bounded (fun _ ↦ P) Y) : Bounded (fun _ ↦ P) X := by
  intro η hη
  obtain ⟨B, hB, hev⟩ := hY η hη
  exact ⟨B, hB, hev.mono (fun m hm ↦ lt_of_le_of_lt
    (measure_mono (fun ω hω ↦ lt_of_lt_of_le hω (hle m ω))) hm)⟩

variable {Ω I q : Type*} [MeasurableSpace Ω] [Fintype q] [DecidableEq q]

/-- **(P0) in the printed operator-norm form implies the hypothesis
`Bounded (fun _ ↦ P) Ahat` of the consistency theorems, indicator
weights.** -/
theorem p0_indicator (P : Measure Ω) (N : ℕ → ℕ) (t : I → ℝ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ) (Bm : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (X : (m : ℕ) → Ω → Matrix (Fin (N m)) q ℝ) (σhat : ℕ → Ω → ℝ)
    (hP0 : Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Bm m ω * X m ω))) :
    Bounded (fun _ ↦ P) (fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (X m ω) (σhat m ω) j)) :=
  bounded_of_norm_le P _ _ (fun m ω ↦ coef_bound (Bm m ω * X m ω) (σhat m ω) _
    (fun s i ↦ threshold (uhat m ω i) (t s))
    (fun s i ↦ by unfold threshold; split_ifs <;> norm_num)
    (fun j s ↦ by rw [oracle_path_apply]; rfl)) hP0

/-- **(P0) in the printed operator-norm form implies the hypothesis
`Bounded (fun _ ↦ P) Ahat` of the consistency theorems, smooth weights.** -/
theorem p0_smooth (P : Measure Ω) (N : ℕ → ℕ) (w : Weight) (t : I → ℝ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ) (Bm : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (X : (m : ℕ) → Ω → Matrix (Fin (N m)) q ℝ) (σhat : ℕ → Ω → ℝ)
    (hP0 : Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Bm m ω * X m ω))) :
    Bounded (fun _ ↦ P) (fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (X m ω) (σhat m ω) j)) :=
  bounded_of_norm_le P _ _ (fun m ω ↦ coef_bound (Bm m ω * X m ω) (σhat m ω) _
    (fun s i ↦ w (uhat m ω i - t s)) (fun s i ↦ w.bounds _)
    (fun j s ↦ by rw [SmoothMatrices.path_apply]; rfl)) hP0

end P0

/-! ### `hatt` for the indicator path on the fitted grid (Lemma `lem:implemented-indicator`) -/

/-- **For indicator weights the grid statistic on the fitted ordering values
equals the whole-line supremum** (one inequality is
`FittedGridConsistency.norm_gridValues_le`): every threshold gives the value
of a tie-block representative, the empty prefix (value zero) or a fitted
ordering value (`TiedIndicatorStatistics.thresholdProcess_representative`,
`thresholdProcess_empty`). -/
theorem indicator_norm_le_grid {I : Type*} {n : ℕ} (t : I → ℝ) (u z : Fin n → ℝ)
    (grid : Fin n → I) (hgrid : ∀ k, t (grid k) = u k) :
    ‖oraclePath t u z‖ ≤ ‖gridValues (oraclePath t u z) grid‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro s
  rw [Real.norm_eq_abs, oracle_path_apply]
  obtain ⟨i, hi⟩ := TiedIndicatorStatistics.thresholdProcess_representative
    (Real.sqrt (n:ℝ))⁻¹ u z (t s)
  change |TiedIndicatorStatistics.thresholdProcess (Real.sqrt (n:ℝ))⁻¹ u z (t s)| ≤ _
  rw [← hi]
  cases i with
  | none =>
    rw [TiedIndicatorStatistics.thresholdProcess_empty, abs_zero]
    exact norm_nonneg _
  | some i =>
    have h : TiedIndicatorStatistics.thresholdProcess (Real.sqrt (n:ℝ))⁻¹ u z
        (GaussianLinear.patternRepresentative u (some i)) = oraclePath t u z (grid i) := by
      rw [oracle_path_apply, hgrid]
      rfl
    rw [h]
    exact abs_gridValues_le_norm _ _ i


/-! ### Theorem `thm:power`, composed, for the four processes and `K_n` -/

section Power

variable {Ω I q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [Fintype q] [DecidableEq q]

/-- **Theorem `thm:power` for the `O_S` indicator process (whole-line KS), Gaussian draws**, from the
printed hypotheses: (S0), (P0) in operator-norm form (`p0_indicator`), (S1),
`n → ∞` and (P1)–(P3).  Conclusions: `primary_statistic_diverges`; the
conditional tightness (`secondary_statistic_tight`, `tight_transfer_off_bad`,
the anchored supremum tail and the path identity); the conditional `p`-value
(`Consistency.consistency_projected_indicator`); `Pr(p̂ ≤ α) → 1` (`mc_pvalue_rejects` with
`RateJoint.joint_tendsto_one`). -/
theorem power_projected_indicator (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c) (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0), printed form: `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`
    Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Qm m ω * Xd m (D m ω))) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- measurability of the rejection event under the joint law
    (∀ m, MeasurableSet {q : Ω × (Fin B → Fin (N m) → ℝ) | α < Consistency.mcPValue B
      ‖What m q.1‖ (fun ξ ↦ ‖Wsec m q.1 ξ‖) q.2}) →
    -- the primary statistic exceeds `(c/2)√n` with probability tending to one
    Tendsto (fun m ↦ P {ω | ‖What m ω‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) ∧
    -- conditional tightness of the secondary statistic (`O_p` form)
    (∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}} < ENNReal.ofReal η') ∧
    -- the conditional `p`-value tends to zero in probability
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0)) ∧
    -- `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B`
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))))
      {q | Consistency.mcPValue B ‖What m q.1‖ (fun ξ ↦ ‖Wsec m q.1 ξ‖) q.2 ≤ α}) atTop (𝓝 1) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hP0 hS1t hS1l hN hP1 hP2 hP3  hE
  have hA : Bounded (fun _ ↦ P) Ahat := p0_indicator P N t uhat Qm (fun m ω ↦ Xd m (D m ω)) σhat hP0
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  have htight := tight_transfer_off_bad P (fun m ↦ standardNormalLaw (Fin (N m))) Wsec
    (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ) -
      correction (Ahat m ω) (Ssharp m ω ξ)) Bad hfit
    (fun m ω hω ξ ↦ path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    (secondary_statistic_tight P (fun m ↦ standardNormalLaw (Fin (N m)))
      (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ)) Ahat Ssharp Tsharp Bad
      hfit (fun m ω hω K ↦ AnchoredSupremum.leading_projected_sup_tail t (G m (D m ω)) (Λhat m ω)
        (hgood m ω hω).2 (uhat m ω) K) hA hS1t hS1l)
  have hp := consistency_projected_indicator t N J P D G Xd βhat Λhat σhat uhat Tsharp What Wstar mfun tn c hc hfit hA hS1t hS1l hN hP1 hP2 hP3
  refine ⟨primary_statistic_diverges P N What Wstar mfun tn c hc hP1 hP2 hP3, htight, hp, ?_⟩
  exact RateJoint.joint_tendsto_one P
    (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))) _ α α le_rfl hE
    (mc_pvalue_rejects P (fun m ↦ standardNormalLaw (Fin (N m))) What Wsec hp B α hα)

/-- **Theorem `thm:power` for the `F` indicator process (whole-line KS), Gaussian draws**, from the
printed hypotheses: (S0), (P0) in operator-norm form (`p0_indicator`), (S1),
`n → ∞` and (P1)–(P3).  Conclusions: `primary_statistic_diverges`; the
conditional tightness (`secondary_statistic_tight`, `tight_transfer_off_bad`,
the anchored supremum tail and the path identity); the conditional `p`-value
(`Consistency.consistency_whitened_indicator`); `Pr(p̂ ≤ α) → 1` (`mc_pvalue_rejects` with
`RateJoint.joint_tendsto_one`). -/
theorem power_whitened_indicator (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c) (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0), printed form: `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`
    Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Bm m ω * Xd m (D m ω))) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- measurability of the rejection event under the joint law
    (∀ m, MeasurableSet {q : Ω × (Fin B → Fin (N m) → ℝ) | α < Consistency.mcPValue B
      ‖What m q.1‖ (fun ξ ↦ ‖Wsec m q.1 ξ‖) q.2}) →
    -- the primary statistic exceeds `(c/2)√n` with probability tending to one
    Tendsto (fun m ↦ P {ω | ‖What m ω‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) ∧
    -- conditional tightness of the secondary statistic (`O_p` form)
    (∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}} < ENNReal.ofReal η') ∧
    -- the conditional `p`-value tends to zero in probability
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0)) ∧
    -- `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B`
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))))
      {q | Consistency.mcPValue B ‖What m q.1‖ (fun ξ ↦ ‖Wsec m q.1 ξ‖) q.2 ≤ α}) atTop (𝓝 1) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hP0 hS1t hS1l hN hP1 hP2 hP3  hE
  have hA : Bounded (fun _ ↦ P) Ahat := p0_indicator P N t uhat Bm (fun m ω ↦ Xd m (D m ω)) σhat hP0
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  have htight := tight_transfer_off_bad P (fun m ↦ standardNormalLaw (Fin (N m))) Wsec
    (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ) -
      correction (Ahat m ω) (Ssharp m ω ξ)) Bad hfit
    (fun m ω hω ξ ↦ path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    (secondary_statistic_tight P (fun m ↦ standardNormalLaw (Fin (N m)))
      (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)) Ahat Ssharp Tsharp Bad
      hfit (fun m ω hω K ↦ AnchoredSupremum.leading_whitened_sup_tail t (G m (D m ω)) (Λhat m ω)
        (hgood m ω hω).2 (uhat m ω) K) hA hS1t hS1l)
  have hp := consistency_whitened_indicator t N J P D G Xd βhat Λhat σhat uhat Tsharp What Wstar mfun tn c hc hfit hA hS1t hS1l hN hP1 hP2 hP3
  refine ⟨primary_statistic_diverges P N What Wstar mfun tn c hc hP1 hP2 hP3, htight, hp, ?_⟩
  exact RateJoint.joint_tendsto_one P
    (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))) _ α α le_rfl hE
    (mc_pvalue_rejects P (fun m ↦ standardNormalLaw (Fin (N m))) What Wsec hp B α hα)

/-- **Theorem `thm:power` for the `O_S` smooth-weight process (finite `λ`, whole-line KS), Gaussian draws**, from the
printed hypotheses: (S0), (P0) in operator-norm form (`p0_smooth`), (S1),
`n → ∞` and (P1)–(P3).  Conclusions: `primary_statistic_diverges`; the
conditional tightness (`secondary_statistic_tight`, `tight_transfer_off_bad`,
the anchored supremum tail and the path identity); the conditional `p`-value
(`Consistency.consistency_projected_smooth`); `Pr(p̂ ≤ α) → 1` (`mc_pvalue_rejects` with
`RateJoint.joint_tendsto_one`). -/
theorem power_projected_smooth (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c) (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0), printed form: `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`
    Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Qm m ω * Xd m (D m ω))) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- measurability of the rejection event under the joint law
    (∀ m, MeasurableSet {q : Ω × (Fin B → Fin (N m) → ℝ) | α < Consistency.mcPValue B
      ‖What m q.1‖ (fun ξ ↦ ‖Wsec m q.1 ξ‖) q.2}) →
    -- the primary statistic exceeds `(c/2)√n` with probability tending to one
    Tendsto (fun m ↦ P {ω | ‖What m ω‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) ∧
    -- conditional tightness of the secondary statistic (`O_p` form)
    (∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}} < ENNReal.ofReal η') ∧
    -- the conditional `p`-value tends to zero in probability
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0)) ∧
    -- `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B`
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))))
      {q | Consistency.mcPValue B ‖What m q.1‖ (fun ξ ↦ ‖Wsec m q.1 ξ‖) q.2 ≤ α}) atTop (𝓝 1) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hP0 hS1t hS1l hN hP1 hP2 hP3  hE
  have hA : Bounded (fun _ ↦ P) Ahat := p0_smooth P N w t uhat Qm (fun m ω ↦ Xd m (D m ω)) σhat hP0
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  have htight := tight_transfer_off_bad P (fun m ↦ standardNormalLaw (Fin (N m))) Wsec
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ) -
      correction (Ahat m ω) (Ssharp m ω ξ)) Bad hfit
    (fun m ω hω ξ ↦ path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    (secondary_statistic_tight P (fun m ↦ standardNormalLaw (Fin (N m)))
      (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ)) Ahat Ssharp Tsharp Bad
      hfit (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_projected_sup_tail w t (G m (D m ω))
        (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K) hA hS1t hS1l)
  have hp := consistency_projected_smooth w t N J P D G Xd βhat Λhat σhat uhat Tsharp What Wstar mfun tn c hc hfit hA hS1t hS1l hN hP1 hP2 hP3
  refine ⟨primary_statistic_diverges P N What Wstar mfun tn c hc hP1 hP2 hP3, htight, hp, ?_⟩
  exact RateJoint.joint_tendsto_one P
    (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))) _ α α le_rfl hE
    (mc_pvalue_rejects P (fun m ↦ standardNormalLaw (Fin (N m))) What Wsec hp B α hα)

/-- **Theorem `thm:power` for the `F` smooth-weight process (finite `λ`, whole-line KS), Gaussian draws**, from the
printed hypotheses: (S0), (P0) in operator-norm form (`p0_smooth`), (S1),
`n → ∞` and (P1)–(P3).  Conclusions: `primary_statistic_diverges`; the
conditional tightness (`secondary_statistic_tight`, `tight_transfer_off_bad`,
the anchored supremum tail and the path identity); the conditional `p`-value
(`Consistency.consistency_whitened_smooth`); `Pr(p̂ ≤ α) → 1` (`mc_pvalue_rejects` with
`RateJoint.joint_tendsto_one`). -/
theorem power_whitened_smooth (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c) (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0), printed form: `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`
    Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Bm m ω * Xd m (D m ω))) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- measurability of the rejection event under the joint law
    (∀ m, MeasurableSet {q : Ω × (Fin B → Fin (N m) → ℝ) | α < Consistency.mcPValue B
      ‖What m q.1‖ (fun ξ ↦ ‖Wsec m q.1 ξ‖) q.2}) →
    -- the primary statistic exceeds `(c/2)√n` with probability tending to one
    Tendsto (fun m ↦ P {ω | ‖What m ω‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) ∧
    -- conditional tightness of the secondary statistic (`O_p` form)
    (∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}} < ENNReal.ofReal η') ∧
    -- the conditional `p`-value tends to zero in probability
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0)) ∧
    -- `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B`
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))))
      {q | Consistency.mcPValue B ‖What m q.1‖ (fun ξ ↦ ‖Wsec m q.1 ξ‖) q.2 ≤ α}) atTop (𝓝 1) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hP0 hS1t hS1l hN hP1 hP2 hP3  hE
  have hA : Bounded (fun _ ↦ P) Ahat := p0_smooth P N w t uhat Bm (fun m ω ↦ Xd m (D m ω)) σhat hP0
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  have htight := tight_transfer_off_bad P (fun m ↦ standardNormalLaw (Fin (N m))) Wsec
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ) -
      correction (Ahat m ω) (Ssharp m ω ξ)) Bad hfit
    (fun m ω hω ξ ↦ path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    (secondary_statistic_tight P (fun m ↦ standardNormalLaw (Fin (N m)))
      (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)) Ahat Ssharp Tsharp Bad
      hfit (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_whitened_sup_tail w t (G m (D m ω))
        (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K) hA hS1t hS1l)
  have hp := consistency_whitened_smooth w t N J P D G Xd βhat Λhat σhat uhat Tsharp What Wstar mfun tn c hc hfit hA hS1t hS1l hN hP1 hP2 hP3
  refine ⟨primary_statistic_diverges P N What Wstar mfun tn c hc hP1 hP2 hP3, htight, hp, ?_⟩
  exact RateJoint.joint_tendsto_one P
    (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))) _ α α le_rfl hE
    (mc_pvalue_rejects P (fun m ↦ standardNormalLaw (Fin (N m))) What Wsec hp B α hα)

/-- **Theorem `thm:power`, implemented statistic `K_n` at a finite scale, for
the `O_S` smooth-weight process (finite `λ`), Gaussian draws**: the printed hypotheses and (P1-G).
Conclusions for `K_n`: `primary_grid_statistic_diverges`, conditional
tightness (`grid_tight_of_path_tight`), the conditional `p`-value
(`FittedGridConsistency.grid_consistency_projected_smooth`) and `Pr(p̂ ≤ α) → 1`
(`grid_mc_pvalue_rejects` with `RateJoint.joint_tendsto_one`). -/
theorem power_grid_projected_smooth (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c) (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0), printed form: `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`
    Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Qm m ω * Xd m (D m ω))) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- (P1-G)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0)) →
    -- measurability of the rejection event under the joint law
    (∀ m, MeasurableSet {q : Ω × (Fin B → Fin (N m) → ℝ) | α < Consistency.mcPValue B
      ‖gridValues (What m q.1) (grid m q.1)‖ (fun ξ ↦ ‖gridValues (Wsec m q.1 ξ) (grid m q.1)‖) q.2}) →
    -- the primary statistic exceeds `(c/2)√n` with probability tending to one
    Tendsto (fun m ↦ P {ω | ‖gridValues (What m ω) (grid m ω)‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) ∧
    -- conditional tightness of the secondary statistic (`O_p` form)
    (∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖gridValues (Wsec m ω ξ) (grid m ω)‖}} < ENNReal.ofReal η') ∧
    -- the conditional `p`-value tends to zero in probability
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤ ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0)) ∧
    -- `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B`
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))))
      {q | Consistency.mcPValue B ‖gridValues (What m q.1) (grid m q.1)‖ (fun ξ ↦ ‖gridValues (Wsec m q.1 ξ) (grid m q.1)‖) q.2 ≤ α}) atTop (𝓝 1) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hP0 hS1t hS1l hN hP1 hP2 hP3 hG hE
  have hA : Bounded (fun _ ↦ P) Ahat := p0_smooth P N w t uhat Qm (fun m ω ↦ Xd m (D m ω)) σhat hP0
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  have htight := tight_transfer_off_bad P (fun m ↦ standardNormalLaw (Fin (N m))) Wsec
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ) -
      correction (Ahat m ω) (Ssharp m ω ξ)) Bad hfit
    (fun m ω hω ξ ↦ path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    (secondary_statistic_tight P (fun m ↦ standardNormalLaw (Fin (N m)))
      (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ)) Ahat Ssharp Tsharp Bad
      hfit (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_projected_sup_tail w t (G m (D m ω))
        (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K) hA hS1t hS1l)
  have hp := grid_consistency_projected_smooth w t N J P D G Xd βhat Λhat σhat uhat Tsharp What Wstar mfun tn grid index c hc hfit hA hS1t hS1l hN hP1 hP2 hP3 hG
  refine ⟨primary_grid_statistic_diverges P N What Wstar mfun tn grid index c hc hP1 hP2 hP3 hG,
    grid_tight_of_path_tight P (fun m ↦ standardNormalLaw (Fin (N m))) N Wsec grid htight, hp, ?_⟩
  exact RateJoint.joint_tendsto_one P
    (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))) _ α α le_rfl hE
    (grid_mc_pvalue_rejects P (fun m ↦ standardNormalLaw (Fin (N m))) N What Wsec grid hp B α hα)

/-- **Theorem `thm:power`, implemented statistic `K_n` at a finite scale, for
the `F` smooth-weight process (finite `λ`), Gaussian draws**: the printed hypotheses and (P1-G).
Conclusions for `K_n`: `primary_grid_statistic_diverges`, conditional
tightness (`grid_tight_of_path_tight`), the conditional `p`-value
(`FittedGridConsistency.grid_consistency_whitened_smooth`) and `Pr(p̂ ≤ α) → 1`
(`grid_mc_pvalue_rejects` with `RateJoint.joint_tendsto_one`). -/
theorem power_grid_whitened_smooth (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c) (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0), printed form: `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`
    Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Bm m ω * Xd m (D m ω))) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- (P1-G)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0)) →
    -- measurability of the rejection event under the joint law
    (∀ m, MeasurableSet {q : Ω × (Fin B → Fin (N m) → ℝ) | α < Consistency.mcPValue B
      ‖gridValues (What m q.1) (grid m q.1)‖ (fun ξ ↦ ‖gridValues (Wsec m q.1 ξ) (grid m q.1)‖) q.2}) →
    -- the primary statistic exceeds `(c/2)√n` with probability tending to one
    Tendsto (fun m ↦ P {ω | ‖gridValues (What m ω) (grid m ω)‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) ∧
    -- conditional tightness of the secondary statistic (`O_p` form)
    (∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖gridValues (Wsec m ω ξ) (grid m ω)‖}} < ENNReal.ofReal η') ∧
    -- the conditional `p`-value tends to zero in probability
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤ ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0)) ∧
    -- `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B`
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))))
      {q | Consistency.mcPValue B ‖gridValues (What m q.1) (grid m q.1)‖ (fun ξ ↦ ‖gridValues (Wsec m q.1 ξ) (grid m q.1)‖) q.2 ≤ α}) atTop (𝓝 1) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hP0 hS1t hS1l hN hP1 hP2 hP3 hG hE
  have hA : Bounded (fun _ ↦ P) Ahat := p0_smooth P N w t uhat Bm (fun m ω ↦ Xd m (D m ω)) σhat hP0
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  have htight := tight_transfer_off_bad P (fun m ↦ standardNormalLaw (Fin (N m))) Wsec
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ) -
      correction (Ahat m ω) (Ssharp m ω ξ)) Bad hfit
    (fun m ω hω ξ ↦ path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    (secondary_statistic_tight P (fun m ↦ standardNormalLaw (Fin (N m)))
      (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)) Ahat Ssharp Tsharp Bad
      hfit (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_whitened_sup_tail w t (G m (D m ω))
        (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K) hA hS1t hS1l)
  have hp := grid_consistency_whitened_smooth w t N J P D G Xd βhat Λhat σhat uhat Tsharp What Wstar mfun tn grid index c hc hfit hA hS1t hS1l hN hP1 hP2 hP3 hG
  refine ⟨primary_grid_statistic_diverges P N What Wstar mfun tn grid index c hc hP1 hP2 hP3 hG,
    grid_tight_of_path_tight P (fun m ↦ standardNormalLaw (Fin (N m))) N Wsec grid htight, hp, ?_⟩
  exact RateJoint.joint_tendsto_one P
    (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))) _ α α le_rfl hE
    (grid_mc_pvalue_rejects P (fun m ↦ standardNormalLaw (Fin (N m))) N What Wsec grid hp B α hα)

/-- **Theorem `thm:power`, implemented statistic `K_n` at `λ = ∞`, for
the `O_S` indicator process, Gaussian draws, without (P1-G)**: the primary path is the
indicator path of the fitted ordering `û` with marks `ê` (`hWhat`) and the
grid is the set of fitted ordering values (`hgrid`), so the grid statistic
equals the whole-line supremum (`indicator_norm_le_grid`, Lemma
`lem:implemented-indicator`).  Conclusions for `K_n`:
`primary_grid_statistic_diverges_of_attained`, conditional tightness, the
conditional `p`-value (`grid_pvalue_tendsto_zero`) and `Pr(p̂ ≤ α) → 1`
(`grid_mc_pvalue_rejects` with `RateJoint.joint_tendsto_one`). -/
theorem power_grid_projected_indicator (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (ehat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hWhat : ∀ m ω, What m ω = oraclePath t (uhat m ω) (ehat m ω))
    (hgrid : ∀ m ω k, t (grid m ω k) = uhat m ω k)
    (c : ℝ) (hc : 0 < c) (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0), printed form: `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`
    Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Qm m ω * Xd m (D m ω))) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- measurability of the rejection event under the joint law
    (∀ m, MeasurableSet {q : Ω × (Fin B → Fin (N m) → ℝ) | α < Consistency.mcPValue B
      ‖gridValues (What m q.1) (grid m q.1)‖ (fun ξ ↦ ‖gridValues (Wsec m q.1 ξ) (grid m q.1)‖) q.2}) →
    -- the primary statistic exceeds `(c/2)√n` with probability tending to one
    Tendsto (fun m ↦ P {ω | ‖gridValues (What m ω) (grid m ω)‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) ∧
    -- conditional tightness of the secondary statistic (`O_p` form)
    (∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖gridValues (Wsec m ω ξ) (grid m ω)‖}} < ENNReal.ofReal η') ∧
    -- the conditional `p`-value tends to zero in probability
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤ ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0)) ∧
    -- `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B`
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))))
      {q | Consistency.mcPValue B ‖gridValues (What m q.1) (grid m q.1)‖ (fun ξ ↦ ‖gridValues (Wsec m q.1 ξ) (grid m q.1)‖) q.2 ≤ α}) atTop (𝓝 1) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hP0 hS1t hS1l hN hP1 hP2 hP3  hE
  have hA : Bounded (fun _ ↦ P) Ahat := p0_indicator P N t uhat Qm (fun m ω ↦ Xd m (D m ω)) σhat hP0
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  have htight := tight_transfer_off_bad P (fun m ↦ standardNormalLaw (Fin (N m))) Wsec
    (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ) -
      correction (Ahat m ω) (Ssharp m ω ξ)) Bad hfit
    (fun m ω hω ξ ↦ path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    (secondary_statistic_tight P (fun m ↦ standardNormalLaw (Fin (N m)))
      (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ)) Ahat Ssharp Tsharp Bad
      hfit (fun m ω hω K ↦ AnchoredSupremum.leading_projected_sup_tail t (G m (D m ω)) (Λhat m ω)
        (hgood m ω hω).2 (uhat m ω) K) hA hS1t hS1l)
  have hatt : ∀ m ω, ‖What m ω‖ ≤ ‖gridValues (What m ω) (grid m ω)‖ := fun m ω ↦ by
    rw [hWhat m ω]
    exact indicator_norm_le_grid t (uhat m ω) (ehat m ω) (grid m ω) (hgrid m ω)
  have hprim := primary_grid_statistic_diverges_of_attained P N What Wstar mfun tn grid c hc hatt
    hP1 hP2 hP3
  have hgt := grid_tight_of_path_tight P (fun m ↦ standardNormalLaw (Fin (N m))) N Wsec grid htight
  have hp := grid_pvalue_tendsto_zero P (fun m ↦ standardNormalLaw (Fin (N m))) N What Wsec grid
    c hc hN hprim hgt
  refine ⟨hprim, hgt, hp, ?_⟩
  exact RateJoint.joint_tendsto_one P
    (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))) _ α α le_rfl hE
    (grid_mc_pvalue_rejects P (fun m ↦ standardNormalLaw (Fin (N m))) N What Wsec grid hp B α hα)

/-- **Theorem `thm:power`, implemented statistic `K_n` at `λ = ∞`, for
the `F` indicator process, Gaussian draws, without (P1-G)**: the primary path is the
indicator path of the fitted ordering `û` with marks `ê` (`hWhat`) and the
grid is the set of fitted ordering values (`hgrid`), so the grid statistic
equals the whole-line supremum (`indicator_norm_le_grid`, Lemma
`lem:implemented-indicator`).  Conclusions for `K_n`:
`primary_grid_statistic_diverges_of_attained`, conditional tightness, the
conditional `p`-value (`grid_pvalue_tendsto_zero`) and `Pr(p̂ ≤ α) → 1`
(`grid_mc_pvalue_rejects` with `RateJoint.joint_tendsto_one`). -/
theorem power_grid_whitened_indicator (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (ehat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hWhat : ∀ m ω, What m ω = oraclePath t (uhat m ω) (ehat m ω))
    (hgrid : ∀ m ω k, t (grid m ω k) = uhat m ω k)
    (c : ℝ) (hc : 0 < c) (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0), printed form: `σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`
    Bounded (fun _ ↦ P) (fun m ω ↦
      (σhat m ω)⁻¹ * (Real.sqrt (N m))⁻¹ * opNorm (Bm m ω * Xd m (D m ω))) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- measurability of the rejection event under the joint law
    (∀ m, MeasurableSet {q : Ω × (Fin B → Fin (N m) → ℝ) | α < Consistency.mcPValue B
      ‖gridValues (What m q.1) (grid m q.1)‖ (fun ξ ↦ ‖gridValues (Wsec m q.1 ξ) (grid m q.1)‖) q.2}) →
    -- the primary statistic exceeds `(c/2)√n` with probability tending to one
    Tendsto (fun m ↦ P {ω | ‖gridValues (What m ω) (grid m ω)‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) ∧
    -- conditional tightness of the secondary statistic (`O_p` form)
    (∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖gridValues (Wsec m ω ξ) (grid m ω)‖}} < ENNReal.ofReal η') ∧
    -- the conditional `p`-value tends to zero in probability
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤ ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0)) ∧
    -- `Pr(p̂ ≤ α) → 1` for the Monte Carlo `p`-value with fixed `B`
    Tendsto (fun m ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))))
      {q | Consistency.mcPValue B ‖gridValues (What m q.1) (grid m q.1)‖ (fun ξ ↦ ‖gridValues (Wsec m q.1 ξ) (grid m q.1)‖) q.2 ≤ α}) atTop (𝓝 1) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hP0 hS1t hS1l hN hP1 hP2 hP3  hE
  have hA : Bounded (fun _ ↦ P) Ahat := p0_indicator P N t uhat Bm (fun m ω ↦ Xd m (D m ω)) σhat hP0
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  have htight := tight_transfer_off_bad P (fun m ↦ standardNormalLaw (Fin (N m))) Wsec
    (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ) -
      correction (Ahat m ω) (Ssharp m ω ξ)) Bad hfit
    (fun m ω hω ξ ↦ path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    (secondary_statistic_tight P (fun m ↦ standardNormalLaw (Fin (N m)))
      (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)) Ahat Ssharp Tsharp Bad
      hfit (fun m ω hω K ↦ AnchoredSupremum.leading_whitened_sup_tail t (G m (D m ω)) (Λhat m ω)
        (hgood m ω hω).2 (uhat m ω) K) hA hS1t hS1l)
  have hatt : ∀ m ω, ‖What m ω‖ ≤ ‖gridValues (What m ω) (grid m ω)‖ := fun m ω ↦ by
    rw [hWhat m ω]
    exact indicator_norm_le_grid t (uhat m ω) (ehat m ω) (grid m ω) (hgrid m ω)
  have hprim := primary_grid_statistic_diverges_of_attained P N What Wstar mfun tn grid c hc hatt
    hP1 hP2 hP3
  have hgt := grid_tight_of_path_tight P (fun m ↦ standardNormalLaw (Fin (N m))) N Wsec grid htight
  have hp := grid_pvalue_tendsto_zero P (fun m ↦ standardNormalLaw (Fin (N m))) N What Wsec grid
    c hc hN hprim hgt
  refine ⟨hprim, hgt, hp, ?_⟩
  exact RateJoint.joint_tendsto_one P
    (fun m ↦ Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N m)))) _ α α le_rfl hE
    (grid_mc_pvalue_rejects P (fun m ↦ standardNormalLaw (Fin (N m))) N What Wsec grid hp B α hα)

end Power

end RateGaussian
end EP

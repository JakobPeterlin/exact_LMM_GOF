import EPKolmogorov
import EPJoint
import ResidualProcesses.ExactConditionalCalibrationFO
import ResidualProcesses.ExactConditionalCalibrationSingle
import ResidualProcesses.ConditionalDiagnosticAssembly

/-! **Audit of assumed hypotheses (16 November 2026).**

Satisfiability of the named cited hypotheses and of the hypothesis bundles of
the main formal theorems of the extension, in a degenerate but legitimate
instance: one observation, no fixed and no random-effect columns
(`ι = Fin 1`, `κ = p = Fin 0`), so that `R = I` and `r = 1`.

* `sudakovFerniqueBM_fin1`, `sudakovFerniqueFinite_fin1`: the cited
  Sudakov–Fernique hypothesis holds on `ℝ¹` for every finite nonempty index
  set (proved here: `E max_k v_k ξ ≤ 1/2 ≤ √(2/π)` because the spread of the
  `v_k` is at most one).
* `gaussianPoincare_fin1`: the cited Gaussian Poincaré hypothesis holds on
  `ℝ¹` (`Var f(ξ) ≤ E(f(ξ) − f(0))² ≤ E ξ² = 1`).
* `noiseDimension_Z0`, `noiseProjection_Z0_mulVec`: `r = 1` and `R y = y`
  for the design without columns.
* `power_bound_ks_hypotheses`, `power_bound_finite_hypotheses`,
  `power_bound_sup_hypotheses`, `power_bound_rms_hypotheses`: every hypothesis
  of the power bounds of Theorem `thm:consistency-main` holds at once in this
  instance (with the indicator weight, `y = 1`, `σ = 1`, offset zero), and
  the theorems apply (the `example`s below).
* `calibration_hypotheses`: the hypotheses of
  `ExactConditionalCalibration.exact_conditional_calibration_general`
  (Theorem `thm:exact-main`, Corollary `cor:blind-main`), of its fitted and
  single-column forms and of `joint_calibration` (Corollary `cor:joint-main`)
  hold for the Gaussian sample on `ℝ¹` with `b = 0`, `A = I` (or `G = 0`);
  `representation_hypotheses`: those of
  `ConditionalDiagnosticAssembly.general_conditional_representation`
  (Proposition `prop:exact-main`) on the product of two Gaussian samples.
* `no_ties_gaussian`, `gaussian_columns_atomless`: the no-ties condition of
  `iid_minp_lower` and `minp_example_B999`, and the atomlessness hypothesis
  of `ExactConditionalCalibrationSingle.minp_pvalue_interval`, hold for iid
  standard Gaussian rows.  (In the instance on `ℝ¹` the reference law of the
  exact test is a two-point law, so the no-ties premise of
  `joint_lower_bound` needs `r ≥ 2`; that case is a written argument in the
  audit section of `README.txt`.)
* `consistency_hypotheses`: the hypotheses (P1)–(P3), `r → ∞` and the power
  bound of `exact_consistency_ks` hold at once for deterministic paths.

Each `example` applies the audited theorem to the instance, so that the
hypotheses are seen to match its statement exactly. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace EP
namespace Audit

open ResidualProcesses Matrix GaussianSubspaces ProjectedLikelihood RandomLMMKernels

/-! ### The standard Gaussian law on `ℝ¹` -/

theorem coord_lipschitz : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  refine LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have h := abs_coord_le (x - y) 0
  simpa using h

theorem integrable_coord :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
  (memLp_of_lipschitz _ 1 coord_lipschitz).integrable one_le_two

theorem integral_coord :
    ∫ x, x 0 ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = 0 := by
  have h := integral_isometry (flip (0 : Fin 1)) (fun x ↦ x 0)
  simp only [flip_apply, ite_true] at h
  rw [integral_neg] at h
  linarith

theorem integrable_norm_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  have hid : MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := IsGaussian.memLp_two_id
  exact hid.norm.integrable_sq

theorem integral_norm_sq_one :
    ∫ x, ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = 1 := by
  have h := integral_norm_sq (r := 1)
  simpa using h

theorem norm_sq_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = u 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

theorem inner_fin1 (u x : EuclideanSpace ℝ (Fin 1)) : ⟪u, x⟫ = u 0 * x 0 := by
  simp [PiLp.inner_apply, mul_comm]

/-- **The cited Sudakov–Fernique hypothesis holds on `ℝ¹`** for every finite
nonempty index set: with `M, m` the largest and smallest `v_k`, the condition
gives `M − m ≤ 1`, so `max_k v_k x ≤ c x + |x|/2` with `c = (M + m)/2`, and
`E max_k v_k ξ ≤ 1/2 ≤ √(2/π)`. -/
theorem sudakovFerniqueBM_fin1 (K : Type*) [Fintype K] [Nonempty K] :
    SudakovFerniqueBM (Fin 1) K := by
  intro v F hF hinc
  set w : K → ℝ := fun k ↦ v k 0 with hw
  set M := univ.sup' univ_nonempty w
  set m := univ.inf' univ_nonempty w
  obtain ⟨kM, -, hkM⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := K)) w
  obtain ⟨km, -, hkm⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := K)) w
  have hspread : M - m ≤ 1 := by
    have h1 := hinc kM km
    rw [norm_sq_fin1] at h1
    have h0 : (v kM - v km) 0 = M - m := by
      rw [show M = w kM from hkM, show m = w km from hkm]
      simp only [PiLp.sub_apply, hw]
    rw [h0] at h1
    have h2 : |F kM - F km| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hF kM).1, (hF kM).2, (hF km).1, (hF km).2]
    have h3 : (M - m) ^ 2 ≤ 1 := h1.trans h2
    nlinarith [sq_nonneg (M - m - 1)]
  set c := (M + m) / 2 with hc
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫) ≤ c * x 0 + (1 + ‖x‖ ^ 2) / 4 := by
    intro x
    apply Finset.sup'_le
    intro k _
    rw [inner_fin1]
    have hwM : w k ≤ M := Finset.le_sup' w (mem_univ k)
    have hwm : m ≤ w k := Finset.inf'_le w (mem_univ k)
    have habs : |x 0| ≤ ‖x‖ := abs_coord_le x 0
    have h1 : |w k - c| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have h2 : (w k - c) * x 0 ≤ |w k - c| * |x 0| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h3 : |w k - c| * |x 0| ≤ 1 / 2 * ‖x‖ :=
      mul_le_mul h1 habs (abs_nonneg _) (by norm_num)
    have h4 : 1 / 2 * ‖x‖ ≤ (1 + ‖x‖ ^ 2) / 4 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have h5 : v k 0 * x 0 = c * x 0 + (w k - c) * x 0 := by
      simp only [hw]
      ring
    rw [h5]
    linarith
  have hL : LipschitzWith ⟨∑ k, ‖v k‖, by positivity⟩
      (fun x ↦ univ.sup' univ_nonempty (fun k ↦ ⟪v k, x⟫)) :=
    supLin_lipschitz v _ (fun k ↦ Finset.single_le_sum (f := fun k ↦ ‖v k‖)
      (fun k _ ↦ norm_nonneg (v k)) (mem_univ k))
  have hint := (memLp_of_lipschitz _ _ hL).integrable one_le_two
  have hA : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * x 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := integrable_coord.const_mul c
  have hB1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 + ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := (integrable_const 1).add integrable_norm_sq
  have hB : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖x‖ ^ 2) / 4)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := hB1.div_const 4
  have hrhs : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * x 0 + (1 + ‖x‖ ^ 2) / 4)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := hA.add hB
  have hval : ∫ x, (c * x 0 + (1 + ‖x‖ ^ 2) / 4) ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) =
      1 / 2 := by
    rw [integral_add hA hB, integral_const_mul, integral_coord, integral_div,
      integral_add (integrable_const 1) integrable_norm_sq, integral_const, integral_norm_sq_one]
    simp
    norm_num
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  calc _ ≤ ∫ x, (c * x 0 + (1 + ‖x‖ ^ 2) / 4) ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
        integral_mono hint hrhs hpt
    _ = 1 / 2 := hval
    _ ≤ _ := hsq

theorem sudakovFerniqueFinite_fin1 : SudakovFerniqueFinite (Fin 1) :=
  fun K _ _ ↦ sudakovFerniqueBM_fin1 K

/-- **The cited Gaussian Poincaré hypothesis holds on `ℝ¹`**:
`Var f(ξ) = Var(f(ξ) − f(0)) ≤ E(f(ξ) − f(0))² ≤ E ξ² = 1`. -/
theorem gaussianPoincare_fin1 : GaussianPoincare (Fin 1) := by
  intro f hf
  have hfm : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    hf.continuous.aestronglyMeasurable
  have hL2 := memLp_of_lipschitz f 1 hf
  rw [← variance_sub_const hfm (f 0)]
  refine (variance_le_expectation_sq (hfm.sub aestronglyMeasurable_const)).trans ?_
  have hsq : Integrable (fun x ↦ (f x - f 0) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    (hL2.sub (memLp_const (f 0))).integrable_sq
  have hle : ∫ x, (f x - f 0) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) ≤
      ∫ x, ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
    refine integral_mono hsq integrable_norm_sq (fun x ↦ ?_)
    have h := hf.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right, NNReal.coe_one, one_mul] at h
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at h2
  rw [integral_norm_sq_one] at hle
  exact hle

/-! ### The design with one observation and no columns -/

/-- No random-effect columns. -/
noncomputable def Z0 : Matrix (Fin 1) (Fin 0) ℝ := 0

/-- No fixed-effect columns. -/
noncomputable def X0 : Matrix (Fin 1) (Fin 0) ℝ := 0

theorem noiseDimension_Z0 : noiseDimension Z0 X0 = 1 := by
  have h := ContrastBasis.contrast_dimension (Matrix.fromCols Z0 X0)
    (Function.injective_of_subsingleton _)
  simpa using h

theorem noiseProjection_Z0_mulVec (y : Fin 1 → ℝ) : noiseProjection Z0 X0 *ᵥ y = y := by
  have hG : Matrix.fromCols Z0 X0 = 0 := by
    ext i j
    rcases j with j | j <;> exact j.elim0
  have h := GeneralProjection.residual_matrix_apply (Matrix.fromCols Z0 X0) y
  rw [hG, GeneralProjection.residual_projection_zero] at h
  unfold noiseProjection
  rw [hG]
  exact WithLp.toLp_injective 2 h

/-- The response `y = 1`. -/
def y1 : Fin 1 → ℝ := fun _ ↦ 1

theorem radius_y1 :
    ‖WithLp.toLp 2 (noiseProjection Z0 X0 *ᵥ y1)‖ ^ 2 / Fintype.card (Fin 1) ≤ (1 : ℝ) ^ 2 := by
  rw [noiseProjection_Z0_mulVec, norm_sq_fin1]
  simp [y1]

theorem primary_y1 : (0 : Fin 1 → ℝ) + (1 : ℝ)⁻¹ • (noiseProjection Z0 X0 *ᵥ y1) = y1 := by
  rw [noiseProjection_Z0_mulVec, inv_one, one_smul, zero_add]

theorem pathVal_one (s : Fin 1 → ℝ) (hs : s 0 = 1) : pathVal s y1 = 1 := by
  simp [pathVal, dotProduct, y1, hs]

/-! ### Theorem `thm:consistency-main`: the power bounds -/

/-- **Every hypothesis of `power_bound_ks` holds at once** (whole-line KS
statistic with the indicator weight, ordering values `u = 0`, `y = 1`,
`σ = 1`, offset zero, any `B`), including the two cited hypotheses. -/
theorem power_bound_ks_hypotheses :
    SudakovFerniqueFinite (Fin 1) ∧ GaussianPoincare (Fin 1) ∧ 0 < noiseDimension Z0 X0 ∧
    (∀ x, 0 ≤ SmoothInstances.indicatorWeight x ∧ SmoothInstances.indicatorWeight x ≤ 1) ∧
    Antitone SmoothInstances.indicatorWeight ∧
    (∀ x, ContinuousWithinAt SmoothInstances.indicatorWeight (Set.Iic x) x) ∧
    (0 : ℝ) < 1 ∧
    ‖WithLp.toLp 2 (noiseProjection Z0 X0 *ᵥ y1)‖ ^ 2 / Fintype.card (Fin 1) ≤ (1 : ℝ) ^ 2 ∧
    0 < ksSeminorm SmoothInstances.indicatorWeight indicator_bounds (0 : Fin 1 → ℝ)
          (0 + (1 : ℝ)⁻¹ • (noiseProjection Z0 X0 *ᵥ y1)) -
        ksSeminorm SmoothInstances.indicatorWeight indicator_bounds (0 : Fin 1 → ℝ) 0 := by
  refine ⟨sudakovFerniqueFinite_fin1, gaussianPoincare_fin1, by rw [noiseDimension_Z0]; norm_num,
    indicator_bounds, indicator_antitone, indicator_left_continuous, one_pos, radius_y1, ?_⟩
  rw [primary_y1, map_zero, sub_zero]
  refine lt_of_lt_of_le one_pos ?_
  rw [ksSeminorm_apply]
  refine le_trans (le_of_eq ?_) (le_ciSup (bddAbove_path _ indicator_bounds 0 y1) 0)
  rw [pathVal_one _ (by simp [weightVec, SmoothInstances.indicatorWeight]), abs_one]

example (B : ℕ) := power_bound_ks sudakovFerniqueFinite_fin1 gaussianPoincare_fin1 Z0 X0
  (by rw [noiseDimension_Z0]; norm_num) SmoothInstances.indicatorWeight indicator_bounds
  indicator_antitone indicator_left_continuous 0 y1 1 one_pos radius_y1 0 B
  power_bound_ks_hypotheses.2.2.2.2.2.2.2.2

/-- **Every hypothesis of `power_bound_finite` holds at once** (one threshold
with weight vector `1`). -/
theorem power_bound_finite_hypotheses :
    (∀ (k : Unit) i, 0 ≤ (fun _ _ ↦ (1 : ℝ) : Unit → Fin 1 → ℝ) k i ∧
      (fun _ _ ↦ (1 : ℝ) : Unit → Fin 1 → ℝ) k i ≤ 1) ∧
    0 < finiteSeminorm (fun _ _ ↦ (1 : ℝ) : Unit → Fin 1 → ℝ)
          (0 + (1 : ℝ)⁻¹ • (noiseProjection Z0 X0 *ᵥ y1)) -
        finiteSeminorm (fun _ _ ↦ (1 : ℝ) : Unit → Fin 1 → ℝ) 0 := by
  refine ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [primary_y1, map_zero, sub_zero, finiteSeminorm_apply]
  refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_univ ())))
  rw [pathVal_one _ rfl, abs_one]

example (B : ℕ) := power_bound_finite sudakovFerniqueFinite_fin1 gaussianPoincare_fin1 Z0 X0
  (by rw [noiseDimension_Z0]; norm_num) (fun _ _ ↦ (1 : ℝ) : Unit → Fin 1 → ℝ)
  power_bound_finite_hypotheses.1 (fun _ _ ↦ Or.inl (fun _ ↦ le_rfl)) y1 1 one_pos radius_y1 0 B
  power_bound_finite_hypotheses.2

/-- The two weight vectors `0 ≤ 1` of a linearly ordered threshold set. -/
def s2 : Fin 2 → Fin 1 → ℝ := fun k _ ↦ (k.val : ℝ)

/-- **Every hypothesis of `power_bound_sup` holds at once** (two thresholds
with weight vectors `0` and `1`, anchor the first). -/
theorem power_bound_sup_hypotheses :
    SudakovFerniqueBM (Fin 1) (Fin 2) ∧ (∀ k i, 0 ≤ s2 k i ∧ s2 k i ≤ 1) ∧
    (∀ i, Monotone (fun k ↦ s2 k i)) ∧ s2 0 = 0 ∧
    0 < supSeminorm s2 (0 + (1 : ℝ)⁻¹ • (noiseProjection Z0 X0 *ᵥ y1)) - supSeminorm s2 0 := by
  refine ⟨sudakovFerniqueBM_fin1 (Fin 2), fun k i ↦ ?_, fun i k l hkl ↦ ?_, ?_, ?_⟩
  · have hk := k.isLt
    simp only [s2]
    constructor
    · positivity
    · have : k.val ≤ 1 := by omega
      exact_mod_cast this
  · simp only [s2]
    exact_mod_cast hkl
  · funext i
    simp [s2]
  · rw [primary_y1, map_zero, sub_zero, supSeminorm_apply]
    refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_univ 1)))
    have h := pathVal_one (s2 1) (by simp [s2])
    unfold pathVal at h
    rw [h, abs_one]

example (B : ℕ) := power_bound_sup (sudakovFerniqueBM_fin1 (Fin 2)) gaussianPoincare_fin1 Z0 X0
  (by rw [noiseDimension_Z0]; norm_num) s2 power_bound_sup_hypotheses.2.1
  power_bound_sup_hypotheses.2.2.1 0 power_bound_sup_hypotheses.2.2.2.1 y1 1 one_pos radius_y1 0 B
  power_bound_sup_hypotheses.2.2.2.2

/-- **Every hypothesis of `power_bound_rms` holds at once** (root-CvM with
threshold law the point mass at `0` and weight vector `1`). -/
theorem power_bound_rms_hypotheses :
    0 < rmsSeminorm (Measure.dirac (0 : ℝ)) (fun _ _ ↦ (1 : ℝ) : ℝ → Fin 1 → ℝ) measurable_const
          (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (0 + (1 : ℝ)⁻¹ • (noiseProjection Z0 X0 *ᵥ y1)) -
        rmsSeminorm (Measure.dirac (0 : ℝ)) (fun _ _ ↦ (1 : ℝ) : ℝ → Fin 1 → ℝ) measurable_const
          (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) 0 := by
  rw [primary_y1, map_zero, sub_zero]
  show 0 < Real.sqrt (∫ t, ((Real.sqrt (Fintype.card (Fin 1)))⁻¹ *
    ((fun _ _ ↦ (1 : ℝ) : ℝ → Fin 1 → ℝ) t ⬝ᵥ y1)) ^ 2 ∂(Measure.dirac (0 : ℝ)))
  simp [dotProduct, y1]

example (B : ℕ) := power_bound_rms (Measure.dirac (0 : ℝ)) (fun _ _ ↦ (1 : ℝ) : ℝ → Fin 1 → ℝ)
  Z0 X0 (by rw [noiseDimension_Z0]; norm_num) measurable_const (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
  y1 1 one_pos radius_y1 0 B power_bound_rms_hypotheses

/-! ### Theorem `thm:exact-main`, Corollaries `cor:joint-main` and `cor:blind-main` -/

/-- **The hypotheses of the exact calibration theorems hold** for the
Gaussian sample on `ℝ¹` (`Ω = ℝ¹`, `P` the standard normal law, `ε = id`,
`b = 0`) with `A = I`: the error law, the independence of `b` and `ε`,
`A R = R` and `r > 0`. -/
theorem calibration_hypotheses :
    HasLaw (id : (Fin 1 → ℝ) → Fin 1 → ℝ) (standardNormalLaw (Fin 1)) (standardNormalLaw (Fin 1)) ∧
    IndepFun (fun _ : Fin 1 → ℝ ↦ (0 : Fin 0 → ℝ)) id (standardNormalLaw (Fin 1)) ∧
    (∀ (q : (Fin 1 → ℝ) × ℝ) (j : Unit),
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) : (Fin 1 → ℝ) × ℝ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
        q j * noiseProjection Z0 X0 = noiseProjection Z0 X0) ∧
    0 < noiseDimension Z0 X0 :=
  ⟨HasLaw.id, indepFun_const_left _ _, fun _ _ ↦ Matrix.one_mul _,
    by rw [noiseDimension_Z0]; norm_num⟩

example := ExactConditionalCalibration.exact_conditional_calibration_general (J := Unit)
  (standardNormalLaw (Fin 1)) Z0 X0 calibration_hypotheses.2.2.2 0 1 zero_le_one
  (fun _ ↦ (0 : Fin 0 → ℝ)) id measurable_const measurable_id calibration_hypotheses.1
  calibration_hypotheses.2.1 (fun _ ↦ 1) measurable_const
  (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) : (Fin 1 → ℝ) × ℝ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
  measurable_const calibration_hypotheses.2.2.1 (fun _ _ ↦ 0) measurable_const

example := joint_calibration (C := Unit)
  (standardNormalLaw (Fin 1)) Z0 X0 calibration_hypotheses.2.2.2 0 1 zero_le_one
  (fun _ ↦ (0 : Fin 0 → ℝ)) id measurable_const measurable_id calibration_hypotheses.1
  calibration_hypotheses.2.1 (fun _ ↦ 1) measurable_const
  (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) : (Fin 1 → ℝ) × ℝ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
  measurable_const calibration_hypotheses.2.2.1 (fun _ ↦ ()) (fun _ _ ↦ 0) (fun _ ↦ measurable_const)

example := ExactConditionalCalibrationFO.exact_conditional_calibration_fitted (J := Unit)
  (standardNormalLaw (Fin 1)) Z0 X0 calibration_hypotheses.2.2.2 0 1 zero_le_one
  (fun _ ↦ (0 : Fin 0 → ℝ)) id measurable_const measurable_id calibration_hypotheses.1
  calibration_hypotheses.2.1 (fun _ ↦ 1) measurable_const (fun _ ↦ 0) measurable_const
  (fun _ ↦ Matrix.PosSemidef.zero) (fun _ _ ↦ 0) measurable_const

example := ExactConditionalCalibrationSingle.exact_conditional_calibration_single
  (standardNormalLaw (Fin 1)) Z0 X0 calibration_hypotheses.2.2.2 0 1 zero_le_one
  (fun _ ↦ (0 : Fin 0 → ℝ)) id measurable_const measurable_id calibration_hypotheses.1
  calibration_hypotheses.2.1 (fun _ ↦ 1) measurable_const
  (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) : (Fin 1 → ℝ) × ℝ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
  measurable_const calibration_hypotheses.2.2.1 (fun _ ↦ 0) measurable_const

/-- **The hypotheses of Proposition `prop:exact-main`
(`ConditionalDiagnosticAssembly.general_conditional_representation`) hold**
on the product of two standard Gaussian samples on `ℝ¹` (errors the first
factor, the fresh simulation draws the second), with `b = 0` and the design
without columns: full rank, the error law, the law of the fresh draws and
the two independences. -/
theorem representation_hypotheses :
    Function.Injective X0.mulVec ∧
    HasLaw (fun ω : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ω.1) (standardNormalLaw (Fin 1))
      ((standardNormalLaw (Fin 1)).prod (standardNormalLaw (Fin 1))) ∧
    IndepFun (fun _ : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (0 : Fin 0 → ℝ)) (fun ω ↦ ω.1)
      ((standardNormalLaw (Fin 1)).prod (standardNormalLaw (Fin 1))) ∧
    HasLaw (fun ω : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ω.2) (standardNormalLaw (Fin 1))
      ((standardNormalLaw (Fin 1)).prod (standardNormalLaw (Fin 1))) ∧
    IndepFun (fun ω : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ((0 : Fin 0 → ℝ), ω.1)) (fun ω ↦ ω.2)
      ((standardNormalLaw (Fin 1)).prod (standardNormalLaw (Fin 1))) := by
  refine ⟨Function.injective_of_subsingleton _, ⟨measurable_fst.aemeasurable, ?_⟩,
    indepFun_const_left _ _, ⟨measurable_snd.aemeasurable, ?_⟩, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
  · exact indepFun_prod (X := fun x : Fin 1 → ℝ ↦ ((0 : Fin 0 → ℝ), x)) (Y := id)
      (by fun_prop) measurable_id

example := ConditionalDiagnosticAssembly.general_conditional_representation
  ((standardNormalLaw (Fin 1)).prod (standardNormalLaw (Fin 1))) Z0 X0
  representation_hypotheses.1 calibration_hypotheses.2.2.2 0 1 zero_le_one
  (fun _ ↦ (0 : Fin 0 → ℝ)) (fun ω ↦ ω.1) (fun ω ↦ ω.2) measurable_const measurable_fst
  measurable_snd representation_hypotheses.2.1 representation_hypotheses.2.2.1
  representation_hypotheses.2.2.2.1 representation_hypotheses.2.2.2.2 (fun _ ↦ 1)
  measurable_const (fun _ ↦ 0) measurable_const (fun _ ↦ Matrix.PosSemidef.zero)

/-- The atomlessness hypothesis of
`ExactConditionalCalibrationSingle.minp_pvalue_interval` holds for the
standard Gaussian law of the column vector. -/
theorem gaussian_columns_atomless (J : Type*) [Fintype J] (j : J) :
    NullSingletonClass ((standardNormalLaw J).map (fun x ↦ x j)) := by
  rw [(standard_normal_coordinate_law j).map_eq]
  exact nullSingletonClass_gaussianReal one_ne_zero

example := ExactConditionalCalibrationSingle.minp_pvalue_interval (standardNormalLaw (Fin 5))
  (gaussian_columns_atomless (Fin 5)) 999 0.05 (by norm_num) (by norm_num)

/-! ### The no-ties condition of the lower bounds -/

/-- **The no-ties condition holds for iid standard Gaussian rows**, so
`iid_minp_lower` and `minp_example_B999` apply non-vacuously. -/
theorem no_ties_gaussian (J : Type*) [Fintype J] (B : ℕ) :
    ∀ᵐ V ∂(Measure.pi (fun _ : Fin (B + 1) ↦ standardNormalLaw J)),
      ∀ c, Function.Injective (fun b ↦ V b c) := by
  rw [ae_all_iff]
  intro c
  have : NullSingletonClass ((standardNormalLaw J).map (fun z : J → ℝ ↦ z c)) := by
    rw [(standard_normal_coordinate_law c).map_eq]
    exact nullSingletonClass_gaussianReal one_ne_zero
  exact FiniteRankCalibration.iid_statistic_injective _ (fun z : J → ℝ ↦ z c)
    (measurable_pi_apply c)

example := minp_example_B999 (standardNormalLaw (Fin 5)) (no_ties_gaussian (Fin 5) 999)

/-! ### Corollary `cor:exact-consistency` -/

/-- The path with value `a` at the single threshold. -/
noncomputable def constPath (a : ℝ) : BoundedProcesses.BoundedPath Unit := lp.single ∞ () a

theorem constPath_apply (a : ℝ) (t : Unit) : constPath a t = a := by
  cases t
  simp [constPath]

/-- **Conditions (P1)–(P3) of `exact_consistency_ks` hold at once** for the
deterministic primary path equal to its oracle version with height one at the
single threshold (`n = 1`, mean function `1`, `c = 1/2`, point mass on a
one-point sample space). -/
theorem consistency_hypotheses :
    Tendsto (fun m : ℕ ↦ Measure.dirac () {ω : Unit |
      |(fun (_ : ℕ) (_ : Unit) (_ : Unit) ↦ (1 : ℝ)) m ω ((fun _ _ ↦ ()) m ω)| < 1 / 2})
      atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ Measure.dirac () {_ω : Unit |
      ε < |constPath 1 () / Real.sqrt ((fun _ ↦ 1 : ℕ → ℕ) m) - 1|}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ Measure.dirac () {_ω : Unit |
      ε < ‖constPath 1 - constPath 1‖ / Real.sqrt ((fun _ ↦ 1 : ℕ → ℕ) m)}) atTop (𝓝 0)) := by
  refine ⟨?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have h : {ω : Unit | |(1 : ℝ)| < 1 / 2} = ∅ := by
      ext ω
      simp only [abs_one, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      norm_num
    simp only [h, measure_empty]
    exact tendsto_const_nhds
  · have h : {ω : Unit | ε < |constPath 1 () / Real.sqrt ((1 : ℕ) : ℝ) - 1|} = ∅ := by
      ext ω
      simp only [constPath_apply, Nat.cast_one, Real.sqrt_one, div_one, sub_self, abs_zero,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hε.le
    simp only [h, measure_empty]
    exact tendsto_const_nhds
  · have h : {ω : Unit | ε < ‖constPath 1 - constPath 1‖ / Real.sqrt ((1 : ℕ) : ℝ)} = ∅ := by
      ext ω
      simp only [sub_self, norm_zero, zero_div, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_lt]
      exact hε.le
    simp only [h, measure_empty]
    exact tendsto_const_nhds

example := exact_consistency_ks (I := Unit) (Measure.dirac ()) (fun _ ↦ 1) (fun _ ↦ one_pos)
  (fun _ _ ↦ constPath 1) (fun _ _ ↦ constPath 1) (fun _ _ _ ↦ 1) (fun _ _ ↦ ()) (1 / 2)
  (by norm_num) consistency_hypotheses.1
  (fun ε hε ↦ by simpa only [constPath_apply] using consistency_hypotheses.2.1 ε hε)
  consistency_hypotheses.2.2 (fun m ↦ (m : ℝ)) tendsto_natCast_atTop_atTop 0 le_rfl
  (fun _ _ ↦ 0) (fun _ _ _ ↦ zero_le)

end Audit
end EP

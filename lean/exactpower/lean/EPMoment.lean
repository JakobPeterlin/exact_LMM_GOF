import ResidualProcesses.SphericalDiagnosticDraw

/-! **Lemma `lem:exact-secondary-moment`**: second moments of the exact
secondary statistics (root-mean-square case, and the second-moment matrix
of a uniform direction on the sphere of `ran R`).

* `integral_ratio`: for `c` standard Gaussian in `ℝ^r`,
  `E(c_i c_j/‖c‖²) = δ_ij/r`, from the invariance of the standard Gaussian
  law under coordinate sign changes and coordinate swaps (both linear
  isometries, `stdGaussian_map`) and `Σ_i c_i²/‖c‖² = 1` off the null origin;
* `direction_moment`: `E((vᵀc)²/‖c‖²) = ‖v‖²/r`, i.e. the second-moment
  matrix of the direction `c/‖c‖` is `I/r`;
* `projected_moment`: in the model, with `R = noiseProjection Z X` and
  `r = noiseDimension Z X = dim ran R`, the direction `u = Rξ/‖Rξ‖` of a
  standard Gaussian `ξ` satisfies `E (sᵀu)² = sᵀRs/r` (second-moment matrix
  `R/r`), through the orthonormal coordinates of `ran R`
  (`GaussianSubspaces.coordinates_law`);
* `secondary_point_moment`, `secondary_point_le`: the first display of the
  lemma, `E w_z(t)² = d² n⁻¹ s_tᵀ R s_t ≤ d²` for weights in `[0,1]`;
* `rms_moment_le`: the root-mean-square case, `E T(w_z)² ≤ d²` for
  `T(w)² = ∫ w² dμ` with any probability measure `μ` and measurable weights. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EP

open ResidualProcesses

section Core

variable {r : ℕ}

/-- `x_i x_j/‖x‖²` (zero at the origin). -/
noncomputable def ratio (i j : Fin r) (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  x i * x j / ‖x‖ ^ 2

theorem coord_sq_le (x : EuclideanSpace ℝ (Fin r)) (i : Fin r) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun k ↦ x k ^ 2) (fun k _ ↦ sq_nonneg (x k))
    (Finset.mem_univ i)

theorem abs_coord_le (x : EuclideanSpace ℝ (Fin r)) (i : Fin r) : |x i| ≤ ‖x‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rw [sq_abs]; exact coord_sq_le x i)

theorem abs_ratio_le (i j : Fin r) (x : EuclideanSpace ℝ (Fin r)) : |ratio i j x| ≤ 1 := by
  unfold ratio
  by_cases h : ‖x‖ = 0
  · simp [h]
  · have hpos : 0 < ‖x‖ ^ 2 := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_mul, sq]
    exact mul_le_mul (abs_coord_le x i) (abs_coord_le x j) (abs_nonneg _) (norm_nonneg _)

theorem ratio_measurable (i j : Fin r) : Measurable (ratio i j) := by
  unfold ratio
  fun_prop

theorem integrable_ratio (i j : Fin r) :
    Integrable (ratio i j) (stdGaussian (EuclideanSpace ℝ (Fin r))) :=
  Integrable.of_bound (ratio_measurable i j).aestronglyMeasurable 1
    (ae_of_all _ (fun x ↦ by rw [Real.norm_eq_abs]; exact abs_ratio_le i j x))

/-- Integrals against the standard Gaussian are invariant under linear
isometries. -/
theorem integral_isometry
    (L : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) :
    ∫ x, g (L x) ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) =
      ∫ x, g x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) := by
  have hmp : MeasurePreserving L (stdGaussian (EuclideanSpace ℝ (Fin r)))
      (stdGaussian (EuclideanSpace ℝ (Fin r))) :=
    ⟨L.continuous.measurable, stdGaussian_map L⟩
  exact hmp.integral_comp L.toHomeomorph.measurableEmbedding g

/-- The sign change of coordinate `i`. -/
noncomputable def flip (i : Fin r) :
    EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun k ↦
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem flip_apply (i k : Fin r) (x : EuclideanSpace ℝ (Fin r)) :
    flip i x k = if k = i then -x k else x k := by
  unfold flip
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs with h <;> simp [h]

/-- The swap of coordinates `i` and `j`. -/
noncomputable def swapIso (i j : Fin r) :
    EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

theorem swapIso_apply (i j k : Fin r) (x : EuclideanSpace ℝ (Fin r)) :
    swapIso i j x k = x (Equiv.swap i j k) := by
  unfold swapIso
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft', Equiv.symm_swap]

theorem integral_ratio_off (i j : Fin r) (hij : i ≠ j) :
    ∫ x, ratio i j x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) = 0 := by
  have h := integral_isometry (flip i) (ratio i j)
  have hflip : ∀ x, ratio i j (flip i x) = -ratio i j x := by
    intro x
    unfold ratio
    rw [LinearIsometryEquiv.norm_map, flip_apply, flip_apply]
    simp [hij.symm, neg_mul, neg_div]
  simp only [hflip, integral_neg] at h
  linarith

theorem integral_ratio_diag (i j : Fin r) :
    ∫ x, ratio i i x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) =
      ∫ x, ratio j j x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) := by
  rw [← integral_isometry (swapIso i j) (ratio i i)]
  congr 1
  funext x
  unfold ratio
  rw [LinearIsometryEquiv.norm_map, swapIso_apply, Equiv.swap_apply_left]

/-- The standard Gaussian charges the origin with probability zero (`r > 0`). -/
theorem ae_ne_zero (hr : 0 < r) :
    ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))), x ≠ 0 := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hn : NullSingletonClass (stdGaussian (EuclideanSpace ℝ (Fin r))) := by
    rw [GaussianPolar.stdGaussian_withDensity]
    infer_instance
  exact compl_mem_ae_iff.mpr (measure_singleton 0)

theorem sum_ratio_diag (x : EuclideanSpace ℝ (Fin r)) (hx : x ≠ 0) :
    ∑ i, ratio i i x = 1 := by
  unfold ratio
  rw [← Finset.sum_div]
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  rw [div_eq_one_iff_eq hpos.ne', EuclideanSpace.real_norm_sq_eq]
  congr 1
  funext i
  ring

/-- **`E(c_i c_j/‖c‖²) = δ_ij/r`** for a standard Gaussian `c` in `ℝ^r`. -/
theorem integral_ratio (hr : 0 < r) (i j : Fin r) :
    ∫ x, ratio i j x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) =
      if i = j then 1 / (r : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    have hsum : ∑ k : Fin r, ∫ x, ratio k k x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) = 1 := by
      rw [← integral_finsetSum _ (fun k _ ↦ integrable_ratio k k)]
      rw [integral_congr_ae (g := fun _ ↦ (1:ℝ))]
      · simp
      · filter_upwards [ae_ne_zero hr] with x hx
        exact sum_ratio_diag x hx
    simp only [integral_ratio_diag _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    field_simp
    linarith
  · exact integral_ratio_off i j hij

/-- The integrand `(vᵀx)²/‖x‖²`. -/
noncomputable def dirSq (v : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (∑ i, v i * x i) ^ 2 / ‖x‖ ^ 2

theorem dirSq_expand (v : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    dirSq v x = ∑ i, ∑ j, (v i * v j) * ratio i j x := by
  unfold dirSq ratio
  rw [sq, Finset.sum_mul_sum, Finset.sum_div]
  congr 1
  funext i
  rw [Finset.sum_div]
  congr 1
  funext j
  ring

theorem integrable_dirSq (v : Fin r → ℝ) :
    Integrable (dirSq v) (stdGaussian (EuclideanSpace ℝ (Fin r))) := by
  have : dirSq v = fun x ↦ ∑ i, ∑ j, (v i * v j) * ratio i j x := funext (dirSq_expand v)
  rw [this]
  exact integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _
    (fun j _ ↦ (integrable_ratio i j).const_mul _))

/-- **The second-moment matrix of a uniform direction is `I/r`**:
`E((vᵀc)²/‖c‖²) = ‖v‖²/r` for a standard Gaussian `c` in `ℝ^r`. -/
theorem direction_moment (hr : 0 < r) (v : Fin r → ℝ) :
    ∫ x, dirSq v x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) = (∑ i, v i ^ 2) / r := by
  simp_rw [dirSq_expand]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _
    (fun j _ ↦ (integrable_ratio i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ (integrable_ratio _ j).const_mul _),
    integral_const_mul, integral_ratio hr, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ]
  simp only [↓reduceIte]
  rw [Finset.sum_div]
  congr 1
  funext i
  ring

end Core

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for a nonnegative function (no integrability). -/
theorem ofReal_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h := enorm_integral_le_lintegral_enorm (μ := μ) f
  rw [Real.enorm_eq_ofReal (integral_nonneg hf)] at h
  simpa only [Real.enorm_eq_ofReal (hf _)] using h

section Model

open Matrix GaussianSubspaces ProjectedLikelihood RandomLMMKernels

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

theorem dot_projection (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (s ξ : ι → ℝ) :
    s ⬝ᵥ (noiseProjection Z X *ᵥ ξ) =
      ∑ k, ((noiseBasis Z X).transpose *ᵥ s) k * coordinates Z X ξ k := by
  rw [← noise_basis_spans, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  rfl

/-- **Second-moment matrix of the projected direction**: for `ξ` standard
Gaussian and `u = Rξ/‖Rξ‖`, `E (sᵀu)² = sᵀ R s / r` with `r = dim ran R`. -/
theorem projected_moment (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (s : ι → ℝ) :
    ∫ ξ, (s ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 /
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖ ^ 2 ∂(standardNormalLaw ι) =
      (s ⬝ᵥ (noiseProjection Z X *ᵥ s)) / noiseDimension Z X := by
  set v := (noiseBasis Z X).transpose *ᵥ s
  have hpt : ∀ ξ, (s ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 /
      ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖ ^ 2 = dirSq v (coordinates Z X ξ) := by
    intro ξ
    rw [dot_projection, SphericalDiagnosticDraw.coordinate_projection_norm]
    rfl
  simp_rw [hpt]
  have hc : (standardNormalLaw ι).map (coordinates Z X) =
      stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X))) :=
    (coordinates_law Z X id measurable_id HasLaw.id).map_eq
  have hm : AEStronglyMeasurable (dirSq v)
      ((standardNormalLaw ι).map (coordinates Z X)) := by
    rw [hc]
    exact (integrable_dirSq v).aestronglyMeasurable
  rw [← integral_map (coordinates_measurable Z X).aemeasurable hm, hc, direction_moment hr]
  congr 1
  rw [← noise_basis_spans, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, v, sq]

/-- Bessel: `sᵀ R s ≤ sᵀ s`. -/
theorem quad_le (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (s : ι → ℝ) :
    s ⬝ᵥ (noiseProjection Z X *ᵥ s) ≤ s ⬝ᵥ s := by
  set N := noiseBasis Z X
  set u := N.transpose *ᵥ s
  have h1 : s ⬝ᵥ (noiseProjection Z X *ᵥ s) = u ⬝ᵥ u := by
    rw [← noise_basis_spans, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have h2 : (N *ᵥ u) ⬝ᵥ (N *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    change ((N.transpose * N) *ᵥ u) ⬝ᵥ u = u ⬝ᵥ u
    rw [noise_basis_orthonormal, Matrix.one_mulVec]
  have h3 : s ⬝ᵥ (N *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have key : (s - N *ᵥ u) ⬝ᵥ (s - N *ᵥ u) = s ⬝ᵥ s - u ⬝ᵥ u := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, h3, dotProduct_comm (N *ᵥ u) s, h3]
    ring
  have hnn : 0 ≤ (s - N *ᵥ u) ⬝ᵥ (s - N *ᵥ u) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg _)
  linarith

theorem integrable_projected (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (s : ι → ℝ) :
    Integrable (fun ξ ↦ (s ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 /
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖ ^ 2) (standardNormalLaw ι) := by
  have hpt : (fun ξ ↦ (s ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 /
      ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖ ^ 2) =
      dirSq ((noiseBasis Z X).transpose *ᵥ s) ∘ coordinates Z X := by
    funext ξ
    simp only [Function.comp_apply]
    rw [dot_projection, SphericalDiagnosticDraw.coordinate_projection_norm]
    rfl
  rw [hpt]
  have hc : (standardNormalLaw ι).map (coordinates Z X) =
      stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X))) :=
    (coordinates_law Z X id measurable_id HasLaw.id).map_eq
  apply Integrable.comp_measurable _ (coordinates_measurable Z X)
  rw [hc]
  exact integrable_dirSq _

/-- The path value `w_z(t)² = n⁻¹ (s_tᵀ z)²` with `z = a Rξ/‖Rξ‖`. -/
theorem point_eq (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (a : ℝ) (s ξ : ι → ℝ) :
    ((Real.sqrt (Fintype.card ι))⁻¹ * (s ⬝ᵥ ((a /
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2 =
      (a ^ 2 / Fintype.card ι) * ((s ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 /
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖ ^ 2) := by
  rw [dotProduct_smul, smul_eq_mul, mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), div_pow]
  ring

/-- **First display of `lem:exact-secondary-moment`.**  With
`z = a u`, `a = ‖z₀‖`, `u = Rξ/‖Rξ‖`, and the path value
`w_z(t) = n^{-1/2} s_tᵀ z`,
`E w_z(t)² = (a²/r) n⁻¹ s_tᵀ R s_t = d² n⁻¹ s_tᵀ R s_t`. -/
theorem secondary_point_moment (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (a : ℝ) (s : ι → ℝ) :
    ∫ ξ, ((Real.sqrt (Fintype.card ι))⁻¹ * (s ⬝ᵥ ((a /
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2
        ∂(standardNormalLaw ι) =
      a ^ 2 / noiseDimension Z X * ((s ⬝ᵥ (noiseProjection Z X *ᵥ s)) / Fintype.card ι) := by
  simp_rw [point_eq Z X a s]
  rw [integral_const_mul, projected_moment Z X hr]
  ring

/-- **The pointwise bound `E w_z(t)² ≤ d²`** for weights in `[0,1]`. -/
theorem secondary_point_le (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (a : ℝ) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    a ^ 2 / noiseDimension Z X * ((s ⬝ᵥ (noiseProjection Z X *ᵥ s)) / Fintype.card ι) ≤
      a ^ 2 / noiseDimension Z X := by
  have hss : s ⬝ᵥ s ≤ Fintype.card ι := by
    simp only [dotProduct]
    calc ∑ i, s i * s i ≤ ∑ _i : ι, (1:ℝ) :=
          Finset.sum_le_sum (fun i _ ↦ by nlinarith [hs i])
      _ = Fintype.card ι := by simp
  have hq := quad_le Z X s
  have hq0 : 0 ≤ s ⬝ᵥ (noiseProjection Z X *ᵥ s) := by
    have : s ⬝ᵥ (noiseProjection Z X *ᵥ s) =
        ((noiseBasis Z X).transpose *ᵥ s) ⬝ᵥ ((noiseBasis Z X).transpose *ᵥ s) := by
      rw [← noise_basis_spans, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [this]
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg _)
  have hd : 0 ≤ a ^ 2 / noiseDimension Z X := by positivity
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
    exact hd
  · have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast hpos
    have : (s ⬝ᵥ (noiseProjection Z X *ᵥ s)) / Fintype.card ι ≤ 1 := by
      rw [div_le_one hn]
      linarith
    calc _ ≤ a ^ 2 / noiseDimension Z X * 1 := by gcongr
      _ = _ := mul_one _

/-- **The root-mean-square case of `lem:exact-secondary-moment`**:
for a probability measure `μ` on thresholds and measurable weights
`t ↦ s_t ∈ [0,1]^n`, the statistic `T(w)² = ∫ w² dμ` satisfies
`E T(w_z)² ≤ d²`, `d² = a²/r` (in `ℝ≥0∞`, which needs no integrability). -/
theorem rms_moment_le (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (a : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ → ι → ℝ) (hsm : Measurable s) (hs : ∀ t i, 0 ≤ s t i ∧ s t i ≤ 1) :
    ∫⁻ ξ, ENNReal.ofReal (∫ t, ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ ((a /
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2 ∂μ)
        ∂(standardNormalLaw ι) ≤ ENNReal.ofReal (a ^ 2 / noiseDimension Z X) := by
  set F : ℝ → (ι → ℝ) → ℝ := fun t ξ ↦ ((Real.sqrt (Fintype.card ι))⁻¹ * (s t ⬝ᵥ ((a /
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2
  have hFm : Measurable (Function.uncurry F) := by
    simp only [F, Function.uncurry_def, dotProduct]
    fun_prop
  calc ∫⁻ ξ, ENNReal.ofReal (∫ t, F t ξ ∂μ) ∂(standardNormalLaw ι)
      ≤ ∫⁻ ξ, ∫⁻ t, ENNReal.ofReal (F t ξ) ∂μ ∂(standardNormalLaw ι) :=
        lintegral_mono (fun ξ ↦ ofReal_integral_le μ (F · ξ) (fun _ ↦ sq_nonneg _))
    _ = ∫⁻ t, ∫⁻ ξ, ENNReal.ofReal (F t ξ) ∂(standardNormalLaw ι) ∂μ := by
        rw [lintegral_lintegral_swap]
        exact (ENNReal.measurable_ofReal.comp (hFm.comp measurable_swap)).aemeasurable
    _ ≤ ∫⁻ _t, ENNReal.ofReal (a ^ 2 / noiseDimension Z X) ∂μ := by
        apply lintegral_mono
        intro t
        show ∫⁻ ξ, ENNReal.ofReal (F t ξ) ∂(standardNormalLaw ι) ≤
          ENNReal.ofReal (a ^ 2 / noiseDimension Z X)
        have hint : Integrable (F t) (standardNormalLaw ι) := by
          have : F t = fun ξ ↦ (a ^ 2 / Fintype.card ι) * ((s t ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 /
              ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖ ^ 2) := funext (point_eq Z X a (s t))
          rw [this]
          exact (integrable_projected Z X (s t)).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun ξ ↦ sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal ((secondary_point_moment Z X hr a (s t)).le.trans
          (secondary_point_le Z X hr a (s t) (hs t)))
    _ = ENNReal.ofReal (a ^ 2 / noiseDimension Z X) := by simp

end Model

end EP

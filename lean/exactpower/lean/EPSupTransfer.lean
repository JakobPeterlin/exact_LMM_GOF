import EPSup

/-! **Lemma `lem:exact-secondary-moment`, supremum case: the transfer step and
the assembled bound.**

* `integral_norm_sq`: `E‖c‖² = r` for a standard Gaussian `c` in `ℝ^r`;
* `polar_moment`: `E(‖c‖² H(c/‖c‖)) = r E H(c/‖c‖)`, from the independence of
  the length and the direction of `c` (`GaussianPolar.gaussian_direction_radius_independent`);
* `sup_transfer`: `E T(w_z)² = d² E T(G)²` for the supremum statistic over a
  finite set of thresholds, with `z = a Rξ/‖Rξ‖`, `d² = a²/r` and
  `G = n^{-1/2} s_tᵀ Rξ`;
* `sup_moment`: **the supremum case of the lemma**, `E T(w_z)² ≤ (1 + 8/π) d²`,
  for weights in `[0,1]` monotone in the threshold with an anchor threshold
  whose weights vanish, under the two cited theorems `SudakovFerniqueBM` and
  `GaussianPoincare` of module `EPSup`;
* `point_abs_le`, `sup_moment_lintegral`: the same bound in the `ℝ≥0∞` form of
  hypothesis `hM` of `exact_power_i`.

The written proof reduces a countable threshold set to finite ones by
monotone convergence; the formal statement is for a finite set. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace EP

open ResidualProcesses

section Polar

variable {r : ℕ}

/-- `E‖c‖² = r` for the standard Gaussian law on `ℝ^r`. -/
theorem integral_norm_sq :
    ∫ x, ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) = r := by
  have hcoord : ∀ i : Fin r, Integrable (fun x : EuclideanSpace ℝ (Fin r) ↦ x i ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin r))) ∧
      ∫ x, x i ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) = 1 := by
    intro i
    set L : StrongDual ℝ (EuclideanSpace ℝ (Fin r)) :=
      innerSL ℝ (EuclideanSpace.single i (1:ℝ))
    have hL : ∀ x, L x = x i := by
      intro x
      simp [L, EuclideanSpace.inner_single_left]
    have hm : MemLp L 2 (stdGaussian (EuclideanSpace ℝ (Fin r))) :=
      memLp_of_lipschitz L ‖L‖₊ L.lipschitzWith
    have hv := variance_dual_stdGaussian L
    have hmean := integral_strongDual_stdGaussian L
    rw [variance_eq_sub hm, hmean] at hv
    have hnorm : ‖L‖ = 1 := by
      simp only [L, innerSL_apply_norm, PiLp.norm_single, norm_one]
    have hfun : (fun x : EuclideanSpace ℝ (Fin r) ↦ x i ^ 2) = L ^ 2 := by
      funext x
      simp [hL]
    refine ⟨by rw [hfun]; exact hm.integrable_sq, ?_⟩
    rw [hfun]
    rw [hnorm] at hv
    linarith
  have hsum : (fun x : EuclideanSpace ℝ (Fin r) ↦ ‖x‖ ^ 2) = fun x ↦ ∑ i, x i ^ 2 :=
    funext EuclideanSpace.real_norm_sq_eq
  rw [hsum, integral_finsetSum _ (fun i _ ↦ (hcoord i).1)]
  simp [(fun i ↦ (hcoord i).2)]

/-- Integrals against the standard Gaussian equal integrals against the
punctured Gaussian (the origin is null). -/
theorem integral_punctured (hr : 0 < r) (F : EuclideanSpace ℝ (Fin r) → ℝ) :
    ∫ x, F x ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) =
      ∫ x, F x.1 ∂(GaussianPolar.puncturedGaussian (ι := Fin r)) := by
  rw [GaussianPolar.puncturedGaussian,
    integral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin r))).compl]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [ae_ne_zero hr] with x hx hx'
  exact absurd (by simpa using hx') hx

/-- **Length and direction**: `E(‖c‖² H(c/‖c‖)) = r E H(c/‖c‖)`. -/
theorem polar_moment (hr : 0 < r) (H : EuclideanSpace ℝ (Fin r) → ℝ) (hH : Measurable H) :
    ∫ x, ‖x‖ ^ 2 * H (‖x‖⁻¹ • x) ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) =
      r * ∫ x, H (‖x‖⁻¹ • x) ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set hom := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin r))
  have hind := GaussianPolar.gaussian_direction_radius_independent (ι := Fin r)
  have hm := hom.measurable
  have hX : AEMeasurable (fun x ↦ (hom x).1) (GaussianPolar.puncturedGaussian (ι := Fin r)) :=
    (measurable_fst.comp hm).aemeasurable
  have hY : AEMeasurable (fun x ↦ (hom x).2) (GaussianPolar.puncturedGaussian (ι := Fin r)) :=
    (measurable_snd.comp hm).aemeasurable
  have hprod := hind.integral_fun_comp_mul_comp hX hY
    (f := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦ H u.1)
    (g := fun ρ : Set.Ioi (0:ℝ) ↦ ρ.1 ^ 2)
    (hH.comp measurable_subtype_coe).aestronglyMeasurable
    ((measurable_subtype_coe.pow_const 2).aestronglyMeasurable)
  have hpt : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin r))),
      ‖x.1‖ ^ 2 * H (‖x.1‖⁻¹ • x.1) = H (hom x).1.1 * (hom x).2.1 ^ 2 := by
    intro x
    rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    ring
  have hdir : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin r))),
      H (‖x.1‖⁻¹ • x.1) = H (hom x).1.1 := by
    intro x
    rw [homeomorphUnitSphereProd_apply_fst_coe]
  have hrad : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin r))),
      ‖x.1‖ ^ 2 = (hom x).2.1 ^ 2 := by
    intro x
    rw [homeomorphUnitSphereProd_apply_snd_coe]
  rw [integral_punctured hr, integral_punctured hr (fun x ↦ H (‖x‖⁻¹ • x))]
  simp_rw [hpt, hdir]
  rw [hprod, mul_comm]
  congr 1
  rw [← integral_norm_sq (r := r), integral_punctured hr]
  simp_rw [hrad]
  rfl

end Polar

section Model

open Matrix GaussianSubspaces ProjectedLikelihood RandomLMMKernels

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p] {K : Type*} [Fintype K] [Nonempty K]

/-- Scaling a finite supremum by a nonnegative constant. -/
theorem sup'_const_mul (c : ℝ) (hc : 0 ≤ c) (f : K → ℝ) :
    univ.sup' univ_nonempty (fun k ↦ c * f k) = c * univ.sup' univ_nonempty f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun k _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ k)) hc)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := K)) f
    rw [hk]
    exact Finset.le_sup' (fun k ↦ c * f k) (Finset.mem_univ k)

/-- The coordinate form `h(c) = max_k |n^{-1/2} u_kᵀ c|` of the supremum statistic. -/
noncomputable def hSup (n : ℝ) {r : ℕ} (u : K → Fin r → ℝ) (c : EuclideanSpace ℝ (Fin r)) : ℝ :=
  univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt n)⁻¹ * ∑ j, u k j * c j|)

theorem hSup_continuous (n : ℝ) {r : ℕ} (u : K → Fin r → ℝ) : Continuous (hSup n u) := by
  unfold hSup
  apply Continuous.finset_sup'_apply
  intro k _
  fun_prop

/-- Homogeneity: `h(t c) = t h(c)` for `t ≥ 0`. -/
theorem hSup_smul (n : ℝ) {r : ℕ} (u : K → Fin r → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (c : EuclideanSpace ℝ (Fin r)) : hSup n u (t • c) = t * hSup n u c := by
  unfold hSup
  rw [← sup'_const_mul t ht]
  congr 1
  funext k
  have : ∑ j, u k j * (t • c) j = t * ∑ j, u k j * c j := by
    rw [Finset.mul_sum]
    congr 1
    funext j
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [this, show (Real.sqrt n)⁻¹ * (t * ∑ j, u k j * c j) =
    t * ((Real.sqrt n)⁻¹ * ∑ j, u k j * c j) by ring, abs_mul, abs_of_nonneg ht]

theorem hSup_zero (n : ℝ) {r : ℕ} (u : K → Fin r → ℝ) : hSup n u 0 = 0 := by
  have h := hSup_smul n u 0 le_rfl 0
  rw [zero_smul, zero_mul] at h
  exact h

/-- Integrals of functions of the residual coordinates. -/
theorem integral_coordinates (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (g : EuclideanSpace ℝ (Fin (noiseDimension Z X)) → ℝ) (hg : Measurable g) :
    ∫ ξ, g (coordinates Z X ξ) ∂(standardNormalLaw ι) =
      ∫ c, g c ∂(stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X)))) := by
  have hc : (standardNormalLaw ι).map (coordinates Z X) =
      stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X))) :=
    (coordinates_law Z X id measurable_id HasLaw.id).map_eq
  rw [← hc, integral_map (coordinates_measurable Z X).aemeasurable hg.aestronglyMeasurable]

/-- **The transfer step of the supremum case**: `E T(w_z)² = (a²/r) E T(G)²`
for `z = a Rξ/‖Rξ‖`, `G(t) = n^{-1/2} s_tᵀ Rξ`, over a finite threshold set. -/
theorem sup_transfer (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (s : K → ι → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    ∫ ξ, (univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt (Fintype.card ι))⁻¹ *
        (s k ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
          (noiseProjection Z X *ᵥ ξ)))|)) ^ 2 ∂(standardNormalLaw ι) =
      a ^ 2 / noiseDimension Z X * ∫ ξ, (univ.sup' univ_nonempty (fun k ↦
        |(Real.sqrt (Fintype.card ι))⁻¹ * (s k ⬝ᵥ (noiseProjection Z X *ᵥ ξ))|)) ^ 2
        ∂(standardNormalLaw ι) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set u : K → Fin (noiseDimension Z X) → ℝ := fun k ↦ (noiseBasis Z X).transpose *ᵥ s k
  set H : EuclideanSpace ℝ (Fin (noiseDimension Z X)) → ℝ := fun c ↦ hSup n u c ^ 2
  have hHm : Measurable H := ((hSup_continuous n u).pow 2).measurable
  have hG : ∀ ξ, univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt n)⁻¹ *
      (s k ⬝ᵥ (noiseProjection Z X *ᵥ ξ))|) = hSup n u (coordinates Z X ξ) := by
    intro ξ
    unfold hSup
    congr 1
    funext k
    rw [dot_projection]
  have hz : ∀ ξ, univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt n)⁻¹ *
      (s k ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
        (noiseProjection Z X *ᵥ ξ)))|) =
      (a / ‖coordinates Z X ξ‖) * hSup n u (coordinates Z X ξ) := by
    intro ξ
    rw [← hG, ← sup'_const_mul _ (div_nonneg ha (norm_nonneg _))]
    congr 1
    funext k
    rw [dotProduct_smul, smul_eq_mul, SphericalDiagnosticDraw.coordinate_projection_norm,
      show (Real.sqrt n)⁻¹ * (a / ‖coordinates Z X ξ‖ * (s k ⬝ᵥ (noiseProjection Z X *ᵥ ξ))) =
        a / ‖coordinates Z X ξ‖ * ((Real.sqrt n)⁻¹ * (s k ⬝ᵥ (noiseProjection Z X *ᵥ ξ))) by ring,
      abs_mul, abs_of_nonneg (div_nonneg ha (norm_nonneg _))]
  have hdir : ∀ c : EuclideanSpace ℝ (Fin (noiseDimension Z X)),
      ((a / ‖c‖) * hSup n u c) ^ 2 = a ^ 2 * H (‖c‖⁻¹ • c) := by
    intro c
    simp only [H]
    rw [hSup_smul n u _ (inv_nonneg.mpr (norm_nonneg _))]
    rw [div_eq_mul_inv]
    ring
  have hfull : ∀ c : EuclideanSpace ℝ (Fin (noiseDimension Z X)),
      hSup n u c ^ 2 = ‖c‖ ^ 2 * H (‖c‖⁻¹ • c) := by
    intro c
    simp only [H]
    by_cases hc : c = 0
    · subst hc
      simp [hSup_zero]
    · rw [hSup_smul n u _ (inv_nonneg.mpr (norm_nonneg _))]
      have : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      field_simp
  simp_rw [hz, hG]
  have hm1 : Measurable (fun c : EuclideanSpace ℝ (Fin (noiseDimension Z X)) ↦
      ((a / ‖c‖) * hSup n u c) ^ 2) :=
    ((measurable_const.div measurable_norm).mul (hSup_continuous n u).measurable).pow_const 2
  rw [integral_coordinates Z X (fun c ↦ ((a / ‖c‖) * hSup n u c) ^ 2) hm1,
    integral_coordinates Z X (fun c ↦ hSup n u c ^ 2) hHm]
  simp_rw [hdir, hfull]
  rw [integral_const_mul, polar_moment hr H hHm]
  have hr' : (0:ℝ) < noiseDimension Z X := by exact_mod_cast hr
  field_simp

/-- `R` is symmetric: `wᵀ R x = xᵀ R w`. -/
theorem proj_symm (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (w x : ι → ℝ) :
    w ⬝ᵥ (noiseProjection Z X *ᵥ x) = x ⬝ᵥ (noiseProjection Z X *ᵥ w) := by
  rw [← noise_basis_spans, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← Matrix.mulVec_transpose, dotProduct_comm]
  simp only [Matrix.transpose_transpose]

/-- `(Rw)ᵀ(Rw) = wᵀ R w`. -/
theorem proj_dot (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (w : ι → ℝ) :
    (noiseProjection Z X *ᵥ w) ⬝ᵥ (noiseProjection Z X *ᵥ w) =
      w ⬝ᵥ (noiseProjection Z X *ᵥ w) := by
  set N := noiseBasis Z X
  have hR : noiseProjection Z X *ᵥ w = N *ᵥ (N.transpose *ᵥ w) := by
    rw [← noise_basis_spans, ← Matrix.mulVec_mulVec]
  rw [hR]
  set u := N.transpose *ᵥ w
  have hL : (N *ᵥ u) ⬝ᵥ (N *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    change ((N.transpose * N) *ᵥ u) ⬝ᵥ u = u ⬝ᵥ u
    rw [noise_basis_orthonormal, Matrix.one_mulVec]
  have hRt : w ⬝ᵥ (N *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hL, hRt]

theorem normsq_v (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (n : ℝ) (hn : 0 < n) (w : ι → ℝ) :
    ‖WithLp.toLp 2 ((Real.sqrt n)⁻¹ • (noiseProjection Z X *ᵥ w))‖ ^ 2 =
      (w ⬝ᵥ (noiseProjection Z X *ᵥ w)) / n := by
  rw [EuclideanSpace.real_norm_sq_eq, ← proj_dot]
  simp only [Pi.smul_apply, smul_eq_mul, dotProduct, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hn.le, div_eq_inv_mul]
  simp only [sq]

/-- **The supremum case of Lemma `lem:exact-secondary-moment`, comparable
weights**: `E T(w_z)² ≤ (1 + 8/π) d²`, `d² = a²/r`, for the supremum over a
finite set of thresholds whose weight vectors lie in `[0,1]^n` and are
pairwise comparable (`s_k ≤ s_l` or `s_l ≤ s_k` coordinatewise, as for
weights monotone in a real threshold), one of them vanishing (anchor `k₀`),
under the two cited theorems. -/
theorem sup_moment_comparable [Nonempty ι] (hSF : SudakovFerniqueBM ι K)
    (hP : GaussianPoincare ι) (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (s : K → ι → ℝ) (hs : ∀ k i, 0 ≤ s k i ∧ s k i ≤ 1)
    (hcomp : ∀ k l, (∀ i, s k i ≤ s l i) ∨ ∀ i, s l i ≤ s k i) (k₀ : K) (h0 : s k₀ = 0)
    (a : ℝ) (ha : 0 ≤ a) :
    ∫ ξ, (univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt (Fintype.card ι))⁻¹ *
        (s k ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
          (noiseProjection Z X *ᵥ ξ)))|)) ^ 2 ∂(standardNormalLaw ι) ≤
      (1 + 8 / Real.pi) * (a ^ 2 / noiseDimension Z X) := by
  rw [sup_transfer Z X hr s a ha]
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := by
    simp only [n]
    exact_mod_cast Fintype.card_pos (α := ι)
  set v : K → EuclideanSpace ℝ ι := fun k ↦
    WithLp.toLp 2 ((Real.sqrt n)⁻¹ • (noiseProjection Z X *ᵥ s k))
  have hpt : ∀ ξ : ι → ℝ, univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt n)⁻¹ *
      (s k ⬝ᵥ (noiseProjection Z X *ᵥ ξ))|) = supStat v (WithLp.toLp 2 ξ) := by
    intro ξ
    unfold supStat
    congr 1
    funext k
    simp only [v, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_smul, smul_eq_mul,
      proj_symm Z X ξ (s k)]
  have hcont : Continuous (supStat v) := by
    unfold supStat
    apply Continuous.finset_sup'_apply
    intro k _
    fun_prop
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ supStat v x ^ 2) :=
    (hcont.pow 2).measurable
  have hint : ∫ ξ, (univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt n)⁻¹ *
      (s k ⬝ᵥ (noiseProjection Z X *ᵥ ξ))|)) ^ 2 ∂(standardNormalLaw ι) =
      ∫ x, supStat v x ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    simp_rw [hpt]
    rw [← map_pi_eq_stdGaussian, integral_map
      (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).aemeasurable
      (by rw [map_pi_eq_stdGaussian]; exact hmeas.aestronglyMeasurable)]
    rfl
  have hsum : ∀ k, 0 ≤ ∑ i, s k i ∧ ∑ i, s k i ≤ n := by
    intro k
    refine ⟨Finset.sum_nonneg (fun i _ ↦ (hs k i).1), ?_⟩
    calc ∑ i, s k i ≤ ∑ _i : ι, (1:ℝ) := Finset.sum_le_sum (fun i _ ↦ (hs k i).2)
      _ = n := by simp [n]
  have hv1 : ∀ k, ‖v k‖ ≤ 1 := by
    intro k
    have h := normsq_v Z X n hn (s k)
    have hss : s k ⬝ᵥ s k ≤ n := by
      simp only [dotProduct]
      calc ∑ i, s k i * s k i ≤ ∑ _i : ι, (1:ℝ) :=
            Finset.sum_le_sum (fun i _ ↦ by nlinarith [hs k i])
        _ = n := by simp [n]
    have hle : (s k ⬝ᵥ (noiseProjection Z X *ᵥ s k)) / n ≤ 1 := by
      rw [div_le_one hn]
      exact (quad_le Z X (s k)).trans hss
    have hsq : ‖v k‖ ^ 2 ≤ 1 := by
      simp only [v]
      rw [h]
      exact hle
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  have hv0 : v k₀ = 0 := by
    simp [v, h0]
  set F : K → ℝ := fun k ↦ (∑ i, s k i) / n
  have hF : ∀ k, 0 ≤ F k ∧ F k ≤ 1 := by
    intro k
    exact ⟨div_nonneg (hsum k).1 hn.le, (div_le_one hn).mpr (hsum k).2⟩
  have hinc : ∀ k l, ‖v k - v l‖ ^ 2 ≤ |F k - F l| := by
    intro k l
    have hdiff : v k - v l =
        WithLp.toLp 2 ((Real.sqrt n)⁻¹ • (noiseProjection Z X *ᵥ (s k - s l))) := by
      simp only [v, Matrix.mulVec_sub, smul_sub, WithLp.toLp_sub]
    rw [hdiff, normsq_v Z X n hn]
    exact increment_le Z X n hn (s k) (s l) (hs k) (hs l) (hcomp k l)
  have hG := sup_gaussian_moment hSF hP v hv1 k₀ hv0 F hF hinc
  rw [hint]
  have hd : 0 ≤ a ^ 2 / (noiseDimension Z X : ℝ) := by positivity
  calc a ^ 2 / (noiseDimension Z X : ℝ) * ∫ x, supStat v x ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι))
      ≤ a ^ 2 / (noiseDimension Z X : ℝ) * (1 + 8 / Real.pi) :=
        mul_le_mul_of_nonneg_left hG hd
    _ = _ := by ring

/-- **The supremum case of Lemma `lem:exact-secondary-moment`**:
`E T(w_z)² ≤ (1 + 8/π) d²`, `d² = a²/r`, for the supremum over a finite,
linearly ordered set of thresholds of weights in `[0,1]` that are monotone in
the threshold and vanish at an anchor threshold `k₀` (a threshold below all
ordering values), under the two cited theorems. -/
theorem sup_moment [Nonempty ι] [LinearOrder K] (hSF : SudakovFerniqueBM ι K)
    (hP : GaussianPoincare ι) (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (s : K → ι → ℝ) (hs : ∀ k i, 0 ≤ s k i ∧ s k i ≤ 1)
    (hmono : ∀ i, Monotone (fun k ↦ s k i)) (k₀ : K) (h0 : s k₀ = 0) (a : ℝ) (ha : 0 ≤ a) :
    ∫ ξ, (univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt (Fintype.card ι))⁻¹ *
        (s k ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
          (noiseProjection Z X *ᵥ ξ)))|)) ^ 2 ∂(standardNormalLaw ι) ≤
      (1 + 8 / Real.pi) * (a ^ 2 / noiseDimension Z X) := by
  refine sup_moment_comparable hSF hP Z X hr s hs (fun k l ↦ ?_) k₀ h0 a ha
  rcases le_total k l with h | h
  · exact Or.inl (fun i ↦ hmono i h)
  · exact Or.inr (fun i ↦ hmono i h)

/-- Each secondary path value is at most `a = ‖z₀‖` in absolute value, for
weights in `[0,1]` (Cauchy–Schwarz in `ran R`). -/
theorem point_abs_le [Nonempty ι] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (a : ℝ) (ha : 0 ≤ a) (ξ : ι → ℝ) :
    |(Real.sqrt (Fintype.card ι))⁻¹ * (s ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
      (noiseProjection Z X *ᵥ ξ)))| ≤ a := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  set u := (noiseBasis Z X).transpose *ᵥ s
  set c := coordinates Z X ξ
  have hcs : (s ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖c‖ ^ 2 := by
    have h1 : s ⬝ᵥ (noiseProjection Z X *ᵥ ξ) = ⟪WithLp.toLp 2 u, c⟫ := by
      rw [dot_projection]
      simp only [c, coordinates, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, u]
      congr 1
      funext j
      ring
    have h2 : ‖WithLp.toLp 2 u‖ ^ 2 ≤ Fintype.card ι := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hu : ∑ j, u j ^ 2 = s ⬝ᵥ (noiseProjection Z X *ᵥ s) := by
        rw [← noise_basis_spans, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        simp only [dotProduct, u, sq]
      rw [hu]
      refine (quad_le Z X s).trans ?_
      simp only [dotProduct]
      calc ∑ i, s i * s i ≤ ∑ _i : ι, (1:ℝ) := Finset.sum_le_sum (fun i _ ↦ by nlinarith [hs i])
        _ = _ := by simp
    rw [h1]
    have h3 := abs_real_inner_le_norm (WithLp.toLp 2 u) c
    have h4 : ⟪WithLp.toLp 2 u, c⟫ ^ 2 ≤ (‖WithLp.toLp 2 u‖ * ‖c‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [mul_pow] at h4
    nlinarith [sq_nonneg ‖c‖]
  have hsq : ((Real.sqrt (Fintype.card ι))⁻¹ * (s ⬝ᵥ ((a /
      ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2 ≤ a ^ 2 := by
    rw [point_eq, SphericalDiagnosticDraw.coordinate_projection_norm]
    by_cases hc0 : ‖c‖ = 0
    · simp only [c] at hc0
      rw [hc0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, mul_zero]
      positivity
    · have hpos : 0 < ‖c‖ ^ 2 := by positivity
      have : (s ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 / ‖coordinates Z X ξ‖ ^ 2 ≤ Fintype.card ι := by
        rw [div_le_iff₀ hpos]
        exact hcs
      calc a ^ 2 / (Fintype.card ι : ℝ) * ((s ⬝ᵥ (noiseProjection Z X *ᵥ ξ)) ^ 2 /
            ‖coordinates Z X ξ‖ ^ 2) ≤ a ^ 2 / (Fintype.card ι : ℝ) * Fintype.card ι := by gcongr
        _ = a ^ 2 := by field_simp
  calc _ = Real.sqrt (((Real.sqrt (Fintype.card ι))⁻¹ * (s ⬝ᵥ ((a /
      ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt hsq
    _ = a := Real.sqrt_sq ha

/-- **The supremum case in the form used by Theorem `thm:exact-power`**
(`ℝ≥0∞`, as hypothesis `hM` of `exact_power_i`): `E T(w_z)² ≤ (1 + 8/π) d²`. -/
theorem sup_moment_lintegral [Nonempty ι] [LinearOrder K] (hSF : SudakovFerniqueBM ι K)
    (hP : GaussianPoincare ι) (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (s : K → ι → ℝ) (hs : ∀ k i, 0 ≤ s k i ∧ s k i ≤ 1)
    (hmono : ∀ i, Monotone (fun k ↦ s k i)) (k₀ : K) (h0 : s k₀ = 0) (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ ξ, ENNReal.ofReal ((univ.sup' univ_nonempty (fun k ↦ |(Real.sqrt (Fintype.card ι))⁻¹ *
        (s k ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
          (noiseProjection Z X *ᵥ ξ)))|)) ^ 2) ∂(standardNormalLaw ι) ≤
      ENNReal.ofReal ((1 + 8 / Real.pi) * (a ^ 2 / noiseDimension Z X)) := by
  set Tz : (ι → ℝ) → ℝ := fun ξ ↦ univ.sup' univ_nonempty (fun k ↦
    |(Real.sqrt (Fintype.card ι))⁻¹ * (s k ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
      (noiseProjection Z X *ᵥ ξ)))|)
  have hTm : Measurable Tz := by
    have : Tz = univ.sup' univ_nonempty (fun k ξ ↦ |(Real.sqrt (Fintype.card ι))⁻¹ *
        (s k ⬝ᵥ ((a / ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) •
          (noiseProjection Z X *ᵥ ξ)))|) := by
      funext ξ
      simp only [Tz, Finset.sup'_apply]
    rw [this]
    apply Finset.measurable_sup'
    intro k _
    simp only [dotProduct]
    fun_prop
  have hbd : ∀ ξ, |Tz ξ ^ 2| ≤ a ^ 2 := by
    intro ξ
    have h1 : 0 ≤ Tz ξ := by
      obtain ⟨k⟩ := (inferInstance : Nonempty K)
      exact (abs_nonneg _).trans (Finset.le_sup' (fun k ↦
        |(Real.sqrt (Fintype.card ι))⁻¹ * (s k ⬝ᵥ ((a /
          ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖) • (noiseProjection Z X *ᵥ ξ)))|)
        (Finset.mem_univ k))
    have h2 : Tz ξ ≤ a := Finset.sup'_le _ _ (fun k _ ↦ point_abs_le Z X (s k) (hs k) a ha ξ)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ h1 h2 2
  have hint : Integrable (fun ξ ↦ Tz ξ ^ 2) (standardNormalLaw ι) :=
    Integrable.of_bound (hTm.pow_const 2).aestronglyMeasurable (a ^ 2)
      (ae_of_all _ (fun ξ ↦ by rw [Real.norm_eq_abs]; exact hbd ξ))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun ξ ↦ sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (sup_moment hSF hP Z X hr s hs hmono k₀ h0 a ha)

end Model

end EP

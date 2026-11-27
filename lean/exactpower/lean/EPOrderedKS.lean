import EPProjectionMaximum
import EPOrderedWeights
import EPKolmogorov

/-! Whole-line KS moment and power for the paper's ordered weights, from
finite Gaussian reflections, Abel summation and the exact radial identity. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
namespace EP
namespace OrderedKS
open ResidualProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels
open ProjectionMaximum GaussianPrefix
variable {ι κ p : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype p] [DecidableEq p]

def cut {n : ℕ} (order : Fin n ≃ ι) (k : Fin (n+1)) (i : ι) : ℝ :=
  if (order.symm i).val < k.val then 1 else 0

theorem cut_prefix {n : ℕ} (order : Fin n ≃ ι) (k : Fin (n+1)) (x : ι → ℝ) :
    cut order k ⬝ᵥ x = prefixSum order k x := by
  unfold cut dotProduct prefixSum
  apply sum_congr rfl; intro i _; by_cases h : (order.symm i).val < k.val <;> simp [h]

theorem scaled_peak {K : Type*} [Fintype K] [Nonempty K] (s : K → ι → ℝ) (x : ι → ℝ) :
    univ.sup' univ_nonempty (fun k ↦ |pathVal (s k) x|) =
      (Real.sqrt (Fintype.card ι))⁻¹ * peak s x := by
  simp_rw [pathVal,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (Fintype.card ι : ℝ))⁻¹)]
  exact sup'_const_mul _ (by positivity) _

theorem prefix_draw {n : ℕ} (order : Fin n ≃ ι) (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hr : 0 < noiseDimension Z X) (a : ℝ) (ha : 0 ≤ a) :
    (∫ ξ, (univ.sup' univ_nonempty (fun k ↦ |pathVal (cut order k) (draw Z X a ξ)|))^2
      ∂(standardNormalLaw ι)) ≤ 2*(a^2/noiseDimension Z X) := by
  let R := noiseProjection Z X
  let P := standardNormalLaw ι
  let s := cut order
  have hpeak : (∫ x, (peak s x)^2 ∂P) ≤ 2*Fintype.card ι := by
    have h := prefix_moment order
    have eq x : (univ.sup' univ_nonempty (fun k : Fin (n+1) ↦ |prefixSum order k x|)) =
        peak s x := by simp only [peak,s,cut_prefix]
    simp_rw [eq] at h
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_peak s)
      (ae_of_all _ (fun _ ↦ sq_nonneg _))] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*(Fintype.card ι:ℝ))).mp
      (by simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_natCast] using h)
  have hR := contract R (GeneralProjection.residual_matrix_symmetric _)
    (GeneralProjection.residual_matrix_idempotent _) s
  have hn : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos (α:=ι)
  have scale : ((Real.sqrt (Fintype.card ι : ℝ))⁻¹)^2 = (Fintype.card ι : ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hn.le]
  rw [show (∫ ξ, (univ.sup' univ_nonempty (fun k ↦ |pathVal (cut order k) (draw Z X a ξ)|))^2 ∂P) =
      (a^2/noiseDimension Z X)*(∫ x, (univ.sup' univ_nonempty (fun k ↦ |pathVal (s k) (R *ᵥ x)|))^2 ∂P) from
      sup_transfer Z X hr s a ha]
  simp_rw [scaled_peak,mul_pow,scale]
  rw [integral_const_mul,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc _ ≤ (Fintype.card ι : ℝ)⁻¹*(2*Fintype.card ι) :=
             mul_le_mul_of_nonneg_left (hR.trans hpeak) (by positivity)
       _ = 2 := by field_simp

theorem whole_line (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σ : ℝ → ℝ) (hs : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1) (hm : Antitone σ)
    (u : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    (∫ ξ, (⨆ t : ℝ, |pathVal (weightVec σ u t) (draw Z X a ξ)|)^2 ∂(standardNormalLaw ι)) ≤
      2*(a^2/noiseDimension Z X) := by
  obtain ⟨order,ho⟩ := OrderedWeights.sorted u
  let s := cut order
  let T := fun ξ ↦ univ.sup' univ_nonempty (fun k ↦ |pathVal (s k) (draw Z X a ξ)|)
  have meas : Measurable T := by
    have eq : T = univ.sup' univ_nonempty (fun k ξ ↦ |pathVal (s k) (draw Z X a ξ)|) := by
      funext x; simp only [T,Finset.sup'_apply]
    rw [eq]; exact Finset.measurable_sup' univ_nonempty (fun k _ ↦ draw_measurable Z X a (s k))
  have hsa k i : 0 ≤ s k i ∧ s k i ≤ 1 := by unfold s cut; split <;> norm_num
  have lo ξ : 0 ≤ T ξ := (abs_nonneg _).trans (le_sup' (fun k ↦ |pathVal (s k) (draw Z X a ξ)|) (mem_univ 0))
  have hi ξ : T ξ ≤ a := Finset.sup'_le _ _ (fun k _ ↦ abs_pathVal_draw_le Z X (s k) (hsa k) a ha ξ)
  have integ : Integrable (fun ξ ↦ (T ξ)^2) (standardNormalLaw ι) :=
    Integrable.of_bound (meas.pow_const 2).aestronglyMeasurable (a^2) (ae_of_all _ (fun ξ ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (lo ξ) (hi ξ) 2))
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ sq_nonneg _)) integ ?_).trans
    (prefix_draw order Z X hr a ha)
  apply ae_of_all; intro ξ
  let f := fun t ↦ |pathVal (weightVec σ u t) (draw Z X a ξ)|
  have bound t : f t ≤ T ξ := by
    have H := OrderedWeights.dominated order (weightVec σ u t) (draw Z X a ξ)
      (fun i ↦ hs _) (fun i j hij ↦ hm (sub_le_sub_right (ho hij) t))
    simp_rw [← cut_prefix] at H
    change |(Real.sqrt (Fintype.card ι))⁻¹ * _| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (Fintype.card ι : ℝ))⁻¹)]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (scaled_peak s _).symm
  have bdd : BddAbove (Set.range f) := ⟨T ξ,by rintro _ ⟨t,rfl⟩; exact bound t⟩
  exact pow_le_pow_left₀ ((abs_nonneg _).trans (le_ciSup bdd (0:ℝ))) (ciSup_le bound) 2

theorem power_whole_line
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hσb : ∀ x, 0 ≤ σw x ∧ σw x ≤ 1) (hanti : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x) (u : ι → ℝ)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hσy : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2)
    (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - ksSeminorm σw hσb u c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ ksSeminorm σw hσb u (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (B * 2 / (noiseDimension Z X *
        ((ksSeminorm σw hσb u (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - ksSeminorm σw hσb u c) /
          Real.sqrt (Fintype.card ι)) ^ 2)) := by
  have hmeas : ∀ a, Measurable (fun ξ ↦ ksSeminorm σw hσb u (draw Z X a ξ)) := by
    intro a
    have : (fun ξ ↦ ksSeminorm σw hσb u (draw Z X a ξ)) =
        fun ξ ↦ ⨆ j, |pathVal (weightVec σw u (ratSeq j)) (draw Z X a ξ)| := by
      funext ξ
      rw [ksSeminorm_apply, sup_real_eq_sup_seq σw hσb hleft u]
    rw [this]
    exact Measurable.iSup (fun j ↦ draw_measurable Z X a _)
  refine power_bound_of_moment (ksSeminorm σw hσb u) 2 (by positivity) Z X hr
    hmeas (fun a ha ↦ ?_) y σ hσ hσy c B hΔ
  refine lintegral_sq_le _ _ (hmeas a) a (fun ξ ↦ apply_nonneg _ _) (fun ξ ↦ ?_) _
    (whole_line Z X hr σw hσb hanti u a ha)
  rw [ksSeminorm_apply]
  exact ciSup_le (fun t ↦ abs_pathVal_draw_le Z X _ (fun i ↦ hσb _) a ha ξ)


theorem grid_moment {K : Type*} [Fintype K] [Nonempty K]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σ : ℝ → ℝ) (hs : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1) (hm : Antitone σ)
    (hleft : ∀ x, ContinuousWithinAt σ (Set.Iic x) x) (u : ι → ℝ) (t : K → ℝ)
    (a : ℝ) (ha : 0 ≤ a) :
    (∫ ξ, (univ.sup' univ_nonempty (fun k ↦ |pathVal (weightVec σ u (t k)) (draw Z X a ξ)|))^2
      ∂(standardNormalLaw ι)) ≤ 2*(a^2/noiseDimension Z X) := by
  let H := fun ξ ↦ ⨆ v : ℝ, |pathVal (weightVec σ u v) (draw Z X a ξ)|
  have meas : Measurable H := by
    simp_rw [H,sup_real_eq_sup_seq σ hs hleft u]
    exact Measurable.iSup (fun j ↦ draw_measurable Z X a _)
  have hf ξ v := abs_pathVal_draw_le Z X (weightVec σ u v) (fun _ ↦ hs _) a ha ξ
  have bdd ξ : BddAbove (Set.range (fun v ↦ |pathVal (weightVec σ u v) (draw Z X a ξ)|)) :=
    ⟨a,by rintro _ ⟨v,rfl⟩; exact hf ξ v⟩
  have hnn ξ : 0 ≤ H ξ := (abs_nonneg _).trans (le_ciSup (bdd ξ) (0:ℝ))
  have hi : Integrable (fun ξ ↦ (H ξ)^2) (standardNormalLaw ι) :=
    Integrable.of_bound (meas.pow_const 2).aestronglyMeasurable (a^2) (ae_of_all _ (fun ξ ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hnn ξ) (ciSup_le (hf ξ)) 2))
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ sq_nonneg _)) hi ?_).trans
    (whole_line Z X hr σ hs hm u a ha)
  apply ae_of_all; intro ξ
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ |pathVal (weightVec σ u (t k)) (draw Z X a ξ)|)
  dsimp only; rw [hk]; exact pow_le_pow_left₀ (abs_nonneg _) (le_ciSup (bdd ξ) (t k)) 2

theorem power_grid {K : Type} [Fintype K] [Nonempty K]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hr : 0 < noiseDimension Z X)
    (σw : ℝ → ℝ) (hs : ∀ v, 0 ≤ σw v ∧ σw v ≤ 1) (hm : Antitone σw)
    (hleft : ∀ x, ContinuousWithinAt σw (Set.Iic x) x)
    (u : ι → ℝ) (t : K → ℝ)
    (y : ι → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hσy : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ ^ 2 / Fintype.card ι ≤ σ ^ 2)
    (c : ι → ℝ) (B : ℕ)
    (hΔ : 0 < finiteSeminorm (fun k ↦ weightVec σw u (t k)) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - finiteSeminorm (fun k ↦ weightVec σw u (t k)) c) :
    (Measure.pi (fun _ : Fin B ↦ standardNormalLaw ι)) {ξs | 1 / ((B:ℝ) + 1) <
      Consistency.mcPValue B (finiteSeminorm (fun k ↦ weightVec σw u (t k)) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)))
        (fun x ↦ finiteSeminorm (fun k ↦ weightVec σw u (t k)) (c + x))
        (fun b ↦ draw Z X (‖WithLp.toLp 2 (noiseProjection Z X *ᵥ y)‖ / σ) (ξs b))} ≤
      ENNReal.ofReal (B * 2 / (noiseDimension Z X *
        ((finiteSeminorm (fun k ↦ weightVec σw u (t k)) (c + σ⁻¹ • (noiseProjection Z X *ᵥ y)) - finiteSeminorm (fun k ↦ weightVec σw u (t k)) c) /
          Real.sqrt (Fintype.card ι)) ^ 2)) := by
  have hmeas : ∀ a, Measurable (fun ξ ↦ finiteSeminorm (fun k ↦ weightVec σw u (t k)) (draw Z X a ξ)) := by
    intro a
    have : (fun ξ ↦ finiteSeminorm (fun k ↦ weightVec σw u (t k)) (draw Z X a ξ)) =
        univ.sup' univ_nonempty (fun k ξ ↦ |pathVal (weightVec σw u (t k)) (draw Z X a ξ)|) := by
      funext ξ
      rw [finiteSeminorm_apply, Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' _ (fun k _ ↦ draw_measurable Z X a (weightVec σw u (t k)))
  refine power_bound_of_moment (finiteSeminorm (fun k ↦ weightVec σw u (t k))) 2 (by positivity) Z X hr hmeas
    (fun a ha ↦ ?_) y σ hσ hσy c B hΔ
  refine lintegral_sq_le _ _ (hmeas a) a (fun ξ ↦ apply_nonneg _ _) (fun ξ ↦ ?_) _
    (grid_moment Z X hr σw hs hm hleft u t a ha)
  rw [finiteSeminorm_apply]
  exact Finset.sup'_le _ _ (fun k _ ↦ abs_pathVal_draw_le Z X (weightVec σw u (t k)) (fun i ↦ hs _) a ha ξ)

end OrderedKS
end EP

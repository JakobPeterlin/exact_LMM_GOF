import EPReflection
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
namespace EP
namespace GaussianPrefix
open ResidualProcesses GaussianSubspaces RandomLMMKernels
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem orthogonal_preserves (U : Matrix ι ι ℝ) (hu : U*U.transpose=1) :
    MeasurePreserving (fun x ↦ U *ᵥ x) (standardNormalLaw ι) (standardNormalLaw ι) := by
  have law := orthonormal_coordinates_law id measurable_id (HasLaw.id (μ:=standardNormalLaw ι))
    U.transpose (by simpa using hu)
  refine ⟨measurable_pi_iff.mpr (fun i ↦ ?_),?_⟩
  · change Measurable (fun x : ι → ℝ ↦ ∑ j, U i j*x j)
    fun_prop
  · simpa using law.map_eq

def signAt {n : ℕ} (order : Fin n ≃ ι) (k : ℕ) (i : ι) : ℝ :=
  if (order.symm i).val<k then 1 else -1

def reflectAt {n : ℕ} (order : Fin n ≃ ι) (k : ℕ) (x : ι → ℝ) (i : ι) := signAt order k i*x i

def prefixSum {n : ℕ} (order : Fin n ≃ ι) (k : ℕ) (x : ι → ℝ) :=
  ∑ i, if (order.symm i).val<k then x i else 0

theorem flip_preserves {n : ℕ} (order : Fin n ≃ ι) (k : ℕ) :
    MeasurePreserving (reflectAt order k) (standardNormalLaw ι) (standardNormalLaw ι) := by
  let U := Matrix.diagonal (signAt order k)
  have hu : U*U.transpose=1 := by
    simp only [U,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]; congr 1; funext i
    unfold signAt; split <;> norm_num
  have eq : (fun x ↦ U *ᵥ x) = reflectAt order k := by
    funext x i; exact Matrix.mulVec_diagonal _ _ _
  rw [← eq]; exact orthogonal_preserves U hu

omit [DecidableEq ι] in
theorem total_moment :
    (∫ x, (∑ i, x i)^2 ∂(standardNormalLaw ι)) = Fintype.card ι := by
  let P := standardNormalLaw ι
  let f := fun (x : ι → ℝ) ↦ ∑ i, x i
  have mem : MemLp f 2 P := memLp_finsetSum _ (fun i _ ↦ (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two)
  have hmean : (∫ x, f x ∂P)=0 := by
    dsimp [f,P]; rw [integral_finsetSum _ (fun i _ ↦ (standard_normal_coordinate_law i).hasGaussianLaw.integrable)]
    simp [(standard_normal_coordinate_law _).integral_eq]
  have hcov := EmpiricalBridge.weighted_normal_covariance _ (standard_normal_independent ι)
    standard_normal_coordinate_law (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [one_mul, sum_const,card_univ,nsmul_eq_mul,mul_one] at hcov
  change cov[f,f;P] = _ at hcov
  rw [covariance_self mem.aemeasurable,variance_eq_sub mem,hmean] at hcov
  simpa [f,P] using hcov

theorem prefix_moment {n : ℕ} (order : Fin n ≃ ι) :
    (∫⁻ x, ENNReal.ofReal ((univ.sup' univ_nonempty (fun k : Fin (n+1) ↦
       |prefixSum order k x|))^2) ∂(standardNormalLaw ι)) ≤ 2*Fintype.card ι := by
  let S (k : Fin (n+1)) (x : ι → ℝ) := prefixSum order k x
  let Z := fun (x : ι → ℝ) ↦ ∑ i, x i
  have hs k : Measurable (S k) := Finset.measurable_sum _ (fun i _ ↦ by
    by_cases h : (order.symm i).val<k.val <;> simp [h,measurable_pi_apply])
  have hz : Measurable Z := Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)
  have past (j k : Fin (n+1)) (hj : j ≤ k) x : S j (reflectAt order k x)=S j x := by
    apply sum_congr rfl; intro i _
    by_cases h : (order.symm i).val<j.val
    · simp [h, reflectAt,signAt,show (order.symm i).val<k.val from lt_of_lt_of_le h hj]
    · simp [h]
  have last (k : Fin (n+1)) (x) : Z (reflectAt order k x)=2*S k x-Z x := by
    dsimp [Z,S,prefixSum]; rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; unfold reflectAt signAt; split <;> ring
  have H := Reflection.second S hs Z hz (fun k x ↦ reflectAt order k x) (fun k ↦ flip_preserves order k)
    past last
  have hm : MemLp Z 2 (standardNormalLaw ι) := memLp_finsetSum _ (fun i _ ↦
    (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two)
  rw [← ofReal_integral_eq_lintegral_ofReal hm.integrable_sq (ae_of_all _ (fun _ ↦ sq_nonneg _))] at H
  simpa only [S,Z,total_moment,ENNReal.ofReal_natCast] using H
end GaussianPrefix
end EP

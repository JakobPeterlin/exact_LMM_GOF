import EPGaussianPrefix

/-! An orthogonal projection contracts the Gaussian second moment of any finite
maximum of absolute linear contrasts. The two reflected Gaussian vectors have
the same law and their midpoint is the projected vector. -/
open MeasureTheory ProbabilityTheory Matrix Finset
namespace EP
namespace ProjectionMaximum
open ResidualProcesses GaussianSubspaces RandomLMMKernels
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]

noncomputable def peak (s : K → ι → ℝ) (x : ι → ℝ) :=
  univ.sup' univ_nonempty (fun k ↦ |s k ⬝ᵥ x|)

theorem measurable_peak (s : K → ι → ℝ) : Measurable (peak s) := by
  have eq : peak s = univ.sup' univ_nonempty (fun k (x : ι → ℝ) ↦ |s k ⬝ᵥ x|) := by
    funext x; simp only [peak,Finset.sup'_apply]
  rw [eq]; apply Finset.measurable_sup'; intro k _; unfold dotProduct; fun_prop

theorem integrable_peak (s : K → ι → ℝ) :
    Integrable (fun x ↦ (peak s x)^2) (standardNormalLaw ι) := by
  let P := standardNormalLaw ι
  have hi k : MemLp (fun x : ι → ℝ ↦ s k ⬝ᵥ x) 2 P := memLp_finsetSum _ (fun i _ ↦
    (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two.const_mul (s k i))
  apply (integrable_finsetSum univ (fun k _ ↦ (hi k).integrable_sq)).mono'
    ((measurable_peak s).pow_const 2).aestronglyMeasurable
  apply ae_of_all; intro x
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ |s k ⬝ᵥ x|)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),peak,hk,sq_abs]
  exact single_le_sum (fun j _ ↦ sq_nonneg (s j ⬝ᵥ x)) (mem_univ k)

theorem contract (R : Matrix ι ι ℝ) (hRt : R.transpose=R) (hR : R*R=R)
    (s : K → ι → ℝ) :
    (∫ x, (peak s (R *ᵥ x))^2 ∂(standardNormalLaw ι)) ≤
      ∫ x, (peak s x)^2 ∂(standardNormalLaw ι) := by
  let U := R+R-1
  have hu : U*U.transpose=1 := by
    simp only [U,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_one,hRt,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hR]
    abel
  let g := fun x ↦ U *ᵥ x
  let P := standardNormalLaw ι
  have mp : MeasurePreserving g P P := GaussianPrefix.orthogonal_preserves U hu
  let F := fun x ↦ (peak s x)^2
  have hi : Integrable F P := integrable_peak s
  have hi' : Integrable (fun x ↦ F (g x)) P := mp.integrable_comp_of_integrable hi
  have eq : (∫ x, F (g x) ∂P) = ∫ x, F x ∂P := by
    have m : AEStronglyMeasurable F (Measure.map g P) := mp.map_eq.symm ▸ hi.aestronglyMeasurable
    rw [← integral_map mp.measurable.aemeasurable m,mp.map_eq]
  have midpoint (x : ι → ℝ) : (peak s (R *ᵥ x))^2 ≤ (F x + F (g x))/2 := by
    obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ |s k ⬝ᵥ (R *ᵥ x)|)
    have hx := le_sup' (fun k ↦ |s k ⬝ᵥ x|) (mem_univ k)
    have hg := le_sup' (fun k ↦ |s k ⬝ᵥ g x|) (mem_univ k)
    change _ ≤ peak s x at hx
    change _ ≤ peak s (g x) at hg
    have sum : s k ⬝ᵥ x + s k ⬝ᵥ g x = 2*(s k ⬝ᵥ (R *ᵥ x)) := by
      simp [g,U,Matrix.sub_mulVec,Matrix.add_mulVec,dotProduct_sub,dotProduct_add]; ring
    have hh := abs_add_le (s k ⬝ᵥ x) (s k ⬝ᵥ g x)
    rw [sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    have h : |s k ⬝ᵥ (R *ᵥ x)| ≤ (peak s x + peak s (g x))/2 := by linarith
    have nn : 0 ≤ (peak s x+peak s (g x))/2 := (abs_nonneg _).trans h
    have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
    change (univ.sup' _ _)^2 ≤ _
    rw [hk]; dsimp only [F]; nlinarith [sq_nonneg (peak s x-peak s (g x))]
  calc _ ≤ ∫ x, (F x+F (g x))/2 ∂P := integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ sq_nonneg _))
              ((hi.add hi').div_const _) (ae_of_all _ midpoint)
       _ = _ := by rw [integral_div,integral_add hi hi',eq]; ring
end ProjectionMaximum
end EP

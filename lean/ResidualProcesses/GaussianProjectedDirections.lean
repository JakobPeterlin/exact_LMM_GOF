import ResidualProcesses.GaussianTwoBlockMarks

/-! The two-sphere kernel has the manuscript's directly observable fresh
Gaussian implementation: normalize the two orthogonal projections of a
single standard Gaussian vector. -/
open Matrix MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace GaussianProjectedDirections
open GaussianMatrixTransforms GaussianTwoEigenspaces GaussianTwoBlockConditioning
open EigenspacePolarReconstruction OrthogonalBlockBasis PredictionMatrices
open GaussianPolar GaussianTwoBlockMarks RandomLMMKernels ConditionalParameterMaps
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def direction (Q : Matrix I I ℝ) (z : I → ℝ) : I → ℝ :=
  (Real.sqrt (sqNorm (Q *ᵥ z)))⁻¹ • (Q *ᵥ z)

theorem direction_measurable (Q : Matrix I I ℝ) : Measurable (direction Q) := by
  unfold direction sqNorm
  fun_prop

/-- Native normalized projected normals equal their basis sphere direction
away from the derived null coordinate origin. -/
theorem direction_identity (Q : Matrix I I ℝ) (hs : Q.transpose=Q) (hi : Q*Q=Q)
    [Nonempty (Fin (dimension Q))] (z : I → ℝ) (hz : coordinates Q 1 z≠0) :
    direction Q z=basis Q *ᵥ (polar (coordinates Q 1 z)).2.1.ofLp := by
  have he := energy Q hs hi 1 (by norm_num) z
  have hp : 0 < sqNorm (Q *ᵥ z) := by rw [he,one_mul]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hr := congrArg (fun v : I → ℝ ↦ (Real.sqrt (sqNorm (Q *ᵥ z)))⁻¹ • v)
    (reconstruction Q hs hi 1 (by norm_num) z hz)
  rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne',one_smul] at hr
  exact hr

/-- Native standard-normal observation covariance is the identity. -/
theorem normal_covariance : covarianceMatrix (fun z : I → ℝ ↦ z) (standardNormalLaw I)=1 := by
  ext i j
  have h := GaussianMatrixLaws.matrix_covariance (1 : Matrix I I ℝ)
    (fun i (z : I → ℝ) ↦ z i) (standard_normal_independent I) standard_normal_coordinate_law i j
  simp only [Matrix.one_mulVec,Matrix.transpose_one,Matrix.mul_one] at h
  exact h

/-- Under a single original standard Gaussian vector, the two constructed
basis directions have the product uniform-sphere law. -/
theorem fresh_sphere_law (E H : Matrix I I ℝ)
    (he : E.transpose=E) (hei : E*E=E) (hh : H.transpose=H) (hhi : H*H=H) (ho : E*H=0)
    [Nonempty (Fin (dimension E))] [Nonempty (Fin (dimension H))] :
    HasLaw (fun z : I → ℝ ↦ ((polar (coordinates E 1 z)).2,(polar (coordinates H 1 z)).2))
      ((surfaceProbability (ι := Fin (dimension E))).prod (surfaceProbability (ι := Fin (dimension H))))
      (standardNormalLaw I) := by
  let P := standardNormalLaw I
  have hg : HasGaussianLaw (fun z : I → ℝ ↦ z) P :=
    iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw) (standard_normal_independent I)
  have hm i : (∫ z : I → ℝ, z i ∂P)=0 := by
    have h := GaussianMatrixLaws.matrix_mean (1 : Matrix I I ℝ)
      (fun i (z : I → ℝ) ↦ z i) standard_normal_coordinate_law i
    simpa only [Matrix.one_mulVec] using h
  have hcE : covarianceMatrix (fun z : I → ℝ ↦ z) P*E=(1 : ℝ) • E := by rw [normal_covariance,Matrix.one_mul,one_smul]
  have hcH : covarianceMatrix (fun z : I → ℝ ↦ z) P*H=(1 : ℝ) • H := by rw [normal_covariance,Matrix.one_mul,one_smul]
  have hc0 : covarianceMatrix (id : (I → ℝ) → (I → ℝ)) P=1 := normal_covariance
  have hGE := coordinates_law P _ measurable_id hg hm E he hei 1 (by norm_num) hcE
  have hGH := coordinates_law P _ measurable_id hg hm H hh hhi 1 (by norm_num) hcH
  have hmE := coordinates_measurable E 1
  have hmH := coordinates_measurable H 1
  have hlE := (polar_summary P (fun _ : I → ℝ ↦ ()) (coordinates E 1) measurable_const hmE hGE (indepFun_const_left () _)).2
  have hlH := (polar_summary P (fun _ : I → ℝ ↦ ()) (coordinates H 1) measurable_const hmH hGH (indepFun_const_left () _)).2
  have hInd : IndepFun (coordinates E 1) (coordinates H 1) P :=
    (GaussianTwoEigenspaces.independent P _ hg E H he hei hh hhi ho 1 1 hcH).comp
      (by fun_prop : Measurable (WithLp.toLp 2 : (Fin (dimension E) → ℝ) → EuclideanSpace ℝ (Fin (dimension E))))
      (by fun_prop : Measurable (WithLp.toLp 2 : (Fin (dimension H) → ℝ) → EuclideanSpace ℝ (Fin (dimension H))))
  exact (hInd.comp polar_measurable.snd polar_measurable.snd).hasLaw_prod hlE hlH

/-- Exact parameter-free fresh-Gaussian representation of the two-block
conditional mark kernel at every possible observed summary. -/
theorem mark_kernel_gaussian (E H : Matrix I I ℝ)
    (he : E.transpose=E) (hei : E*E=E) (hh : H.transpose=H) (hhi : H*H=H) (ho : E*H=0)
    [Nonempty (Fin (dimension E))] [Nonempty (Fin (dimension H))]
    (scale : ((I → ℝ) × ℝ × ℝ) → ℝ) (hscale : Measurable scale) (q : (I → ℝ) × ℝ × ℝ) :
    markKernel E H scale hscale q=(standardNormalLaw I).map
      (fun z ↦ (scale q)⁻¹ • (Real.sqrt q.2.1 • direction E z+Real.sqrt q.2.2 • direction H z)) := by
  let P := standardNormalLaw I
  have hg : HasGaussianLaw (fun z : I → ℝ ↦ z) P :=
    iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw) (standard_normal_independent I)
  have hm i : (∫ z : I → ℝ, z i ∂P)=0 := by
    have h := GaussianMatrixLaws.matrix_mean (1 : Matrix I I ℝ)
      (fun i (z : I → ℝ) ↦ z i) standard_normal_coordinate_law i
    simpa only [Matrix.one_mulVec] using h
  have hc0 : covarianceMatrix (id : (I → ℝ) → (I → ℝ)) P=1 := normal_covariance
  have hGE := coordinates_law P _ measurable_id hg hm E he hei 1 (by norm_num)
    (by rw [hc0,Matrix.one_mul,one_smul])
  have hGH := coordinates_law P _ measurable_id hg hm H hh hhi 1 (by norm_num)
    (by rw [hc0,Matrix.one_mul,one_smul])
  have hnE := coordinates_nonzero P E 1 id hGE
  have hnH := coordinates_nonzero P H 1 id hGH
  rw [markKernel,parameter_map_apply,Kernel.const_apply,← (fresh_sphere_law E H he hei hh hhi ho).map_eq]
  have hmf : Measurable (fun v ↦ marks E H scale (q,v)) :=
    (marks_measurable E H scale hscale).comp (measurable_const.prodMk measurable_id)
  have hmd : Measurable (fun z ↦ ((polar (coordinates E 1 z)).2,(polar (coordinates H 1 z)).2)) :=
    (polar_measurable.comp (coordinates_measurable E 1)).snd.prodMk
      (polar_measurable.comp (coordinates_measurable H 1)).snd
  rw [Measure.map_map hmf hmd]
  apply Measure.map_congr
  filter_upwards [hnE,hnH] with z hzE hzH
  dsimp only [Function.comp_def,marks]
  rw [direction_identity E he hei z hzE,direction_identity H hh hhi z hzH]

/-- Direct fresh-Gaussian implementation of the displayed two-direction law. -/
noncomputable def freshMarks (E H : Matrix I I ℝ) (scale : ((I → ℝ) × ℝ × ℝ) → ℝ)
    (v : ((I → ℝ) × ℝ × ℝ) × (I → ℝ)) : I → ℝ :=
  (scale v.1)⁻¹ • (Real.sqrt v.1.2.1 • direction E v.2+Real.sqrt v.1.2.2 • direction H v.2)

theorem fresh_marks_measurable (E H : Matrix I I ℝ) (scale : ((I → ℝ) × ℝ × ℝ) → ℝ)
    (hscale : Measurable scale) : Measurable (freshMarks E H scale) := by
  unfold freshMarks
  exact ((hscale.comp measurable_fst).inv).smul
    (((Real.continuous_sqrt.measurable.comp measurable_fst.snd.fst).smul
      ((direction_measurable E).comp measurable_snd)).add
      ((Real.continuous_sqrt.measurable.comp measurable_fst.snd.snd).smul
        ((direction_measurable H).comp measurable_snd)))
noncomputable def freshKernel (E H : Matrix I I ℝ) (scale : ((I → ℝ) × ℝ × ℝ) → ℝ)
    (hscale : Measurable scale) := parameterMap
      (Kernel.const ((I → ℝ) × ℝ × ℝ) (standardNormalLaw I))
      (freshMarks E H scale) (fresh_marks_measurable E H scale hscale)

/-- The derived sphere kernel equals the actual normalized fresh-Gaussian
kernel, at every summary and with no unknown covariance parameters. -/
theorem kernel_identity (E H : Matrix I I ℝ)
    (he : E.transpose=E) (hei : E*E=E) (hh : H.transpose=H) (hhi : H*H=H) (ho : E*H=0)
    [Nonempty (Fin (dimension E))] [Nonempty (Fin (dimension H))]
    (scale : ((I → ℝ) × ℝ × ℝ) → ℝ) (hscale : Measurable scale) :
    markKernel E H scale hscale=freshKernel E H scale hscale := by
  ext q : 1
  rw [mark_kernel_gaussian E H he hei hh hhi ho scale hscale q,
    freshKernel,parameter_map_apply,Kernel.const_apply]
  rfl
end GaussianProjectedDirections
end ResidualProcesses

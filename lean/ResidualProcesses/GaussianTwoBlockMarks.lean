import ResidualProcesses.EigenspacePolarReconstruction

/-! Conditional two-block projected marks from a single original Gaussian
sample, with the actual observed complementary response and energies. -/
open Matrix MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace GaussianTwoBlockMarks
open OrthogonalBlockBasis GaussianMatrixTransforms GaussianTwoBlockConditioning
open EigenspacePolarReconstruction PredictionMatrices ConditionalParameterMaps GaussianPolar
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def summary (E H : Matrix I I ℝ) (y : I → ℝ) :=
  ((1-E-H) *ᵥ y,(sqNorm (E *ᵥ y),sqNorm (H *ᵥ y)))

theorem summary_measurable (E H : Matrix I I ℝ) : Measurable (summary E H) := by
  unfold summary sqNorm
  fun_prop

noncomputable def marks (E H : Matrix I I ℝ) (scale : ((I → ℝ) × ℝ × ℝ) → ℝ)
    (v : ((I → ℝ) × ℝ × ℝ) ×
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (dimension E))) 1 ×
       Metric.sphere (0 : EuclideanSpace ℝ (Fin (dimension H))) 1)) : I → ℝ :=
  (scale v.1)⁻¹ • (Real.sqrt v.1.2.1 • (basis E *ᵥ v.2.1.1.ofLp)+
    Real.sqrt v.1.2.2 • (basis H *ᵥ v.2.2.1.ofLp))

theorem marks_measurable (E H : Matrix I I ℝ) (scale : ((I → ℝ) × ℝ × ℝ) → ℝ)
    (hscale : Measurable scale) : Measurable (marks E H scale) := by
  unfold marks
  fun_prop

noncomputable def markKernel (E H : Matrix I I ℝ) (scale : ((I → ℝ) × ℝ × ℝ) → ℝ)
    (hscale : Measurable scale) := parameterMap
      (Kernel.const ((I → ℝ) × ℝ × ℝ)
        ((surfaceProbability (ι := Fin (dimension E))).prod (surfaceProbability (ι := Fin (dimension H)))))
      (marks E H scale) (marks_measurable E H scale hscale)

/-- Full original-sample two-sphere conditional mark law. The conditions
are native covariance/projector identities, not conditional-law premises. -/
theorem conditional_kernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E H : Matrix I I ℝ) (he : E.transpose=E) (hei : E*E=E)
    (hh : H.transpose=H) (hhi : H*H=H) (ho : E*H=0)
    [Nonempty (Fin (dimension E))] [Nonempty (Fin (dimension H))]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (μ : I → ℝ) (heμ : E *ᵥ μ=0) (hhμ : H *ᵥ μ=0)
    (ε : Ω → I → ℝ) (hmε : Measurable ε) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hce : covarianceMatrix ε P*E=a • E) (hch : covarianceMatrix ε P*H=b • H)
    (scale : ((I → ℝ) × ℝ × ℝ) → ℝ) (hscale : Measurable scale) :
    (P.map (fun ω ↦ (summary E H (μ+ε ω),
      (scale (summary E H (μ+ε ω)))⁻¹ • ((E+H) *ᵥ (μ+ε ω))))).IsCondKernel
      (markKernel E H scale hscale) := by
  let G := fun ω ↦ coordinates E a (ε ω)
  let J := fun ω ↦ coordinates H b (ε ω)
  let U := fun ω ↦ (1-E-H) *ᵥ (μ+ε ω)
  have hG : Measurable G := (coordinates_measurable E a).comp hmε
  have hJ : Measurable J := (coordinates_measurable H b).comp hmε
  have hU : Measurable U := by dsimp only [U]; fun_prop
  have hlG := coordinates_law P ε hmε hε hmean E he hei a ha hce
  have hlJ := coordinates_law P ε hmε hε hmean H hh hhi b hb hch
  have hi0 := GaussianTwoEigenspaces.summary_independent P ε hε E H he hei hh hhi ho a b hce hch
  have hi : IndepFun U (fun ω ↦ (G ω,J ω)) P := by
    have hm1 : Measurable (fun v : I → ℝ ↦ (1-E-H) *ᵥ μ+v) := by fun_prop
    have hm2 : Measurable (fun v : (Fin (dimension E) → ℝ) × (Fin (dimension H) → ℝ) ↦
        (WithLp.toLp 2 v.1,WithLp.toLp 2 v.2)) := by fun_prop
    simpa only [U,G,J,coordinates,Matrix.mulVec_add,Function.comp_def] using hi0.comp hm1 hm2
  have hiGJ : IndepFun G J P := by
    exact (GaussianTwoEigenspaces.independent P ε hε E H he hei hh hhi ho a b hch).comp
      (by fun_prop : Measurable (WithLp.toLp 2 : (Fin (dimension E) → ℝ) → EuclideanSpace ℝ (Fin (dimension E))))
      (by fun_prop : Measurable (WithLp.toLp 2 : (Fin (dimension H) → ℝ) → EuclideanSpace ℝ (Fin (dimension H))))
  let g := fun v : ((I → ℝ) × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ) ↦
    (v.1.1,(a*v.2.1^2,b*v.1.2.1^2))
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hk := two_block_conditional P U G J hU hG hJ hlG hlJ hi hiGJ g hg
    (marks E H scale) (marks_measurable E H scale hscale)
  have hE : ∀ᵐ ω ∂P, G ω≠0 := coordinates_nonzero P E a ε hlG
  have hH : ∀ᵐ ω ∂P, J ω≠0 := coordinates_nonzero P H b ε hlJ
  have hs ω (hzE : G ω≠0) (hzH : J ω≠0) :
      g ((U ω,(polar (J ω)).1),(polar (G ω)).1)=summary E H (μ+ε ω) := by
    dsimp only [g,summary,U]
    simp only [radius_eq_norm _ hzE,radius_eq_norm _ hzH,
      Matrix.mulVec_add,heμ,hhμ,zero_add,
      energy E he hei a ha,energy H hh hhi b hb]
    rfl
  have heq : (fun ω ↦ (summary E H (μ+ε ω),
      (scale (summary E H (μ+ε ω)))⁻¹ • ((E+H) *ᵥ (μ+ε ω)))) =ᵐ[P]
      (fun ω ↦ (g ((U ω,(polar (J ω)).1),(polar (G ω)).1),
        marks E H scale (g ((U ω,(polar (J ω)).1),(polar (G ω)).1),
          ((polar (G ω)).2,(polar (J ω)).2)))) := by
    filter_upwards [hE,hH] with ω hzE hzH
    rw [hs ω hzE hzH]
    apply congrArg (fun v : I → ℝ ↦ (summary E H (μ+ε ω),v))
    dsimp only [marks]
    simp only [Matrix.add_mulVec,Matrix.mulVec_add,heμ,hhμ,zero_add]
    congr 1
    change E *ᵥ ε ω+H *ᵥ ε ω=
      Real.sqrt (sqNorm (E *ᵥ (μ+ε ω))) • (basis E *ᵥ (polar (G ω)).2.1.ofLp)+
      Real.sqrt (sqNorm (H *ᵥ (μ+ε ω))) • (basis H *ᵥ (polar (J ω)).2.1.ofLp)
    simp only [Matrix.mulVec_add,heμ,hhμ,zero_add]
    exact congrArg₂ (fun v w : I → ℝ ↦ v+w)
      (reconstruction E he hei a ha (ε ω) hzE) (reconstruction H hh hhi b hb (ε ω) hzH)
  rw [Measure.map_congr heq]
  exact hk
end GaussianTwoBlockMarks
end ResidualProcesses

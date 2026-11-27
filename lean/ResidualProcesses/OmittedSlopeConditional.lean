import ResidualProcesses.OmittedSlopeSampling
import ResidualProcesses.OmittedSlopeGrowth
import ResidualProcesses.GaussianTwoBlockMarks

/-! Exact two-sphere conditional residual law in the original omitted-slope
model, conditioned on the actual complementary response and both energies.
The kernel is independent of all unknown sampling variance parameters. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
namespace ResidualProcesses
namespace OmittedSlopeConditional
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeGeometry
open GaussianMatrixTransforms OrthogonalBlockBasis
variable {L Ω : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

/-- The original Gaussian response gives the stated two independent sphere
directions conditionally on the actual response summary. Native geometry,
covariance actions and mean removal are all discharged here. This theorem
concerns R*y marks; the actual diagnostic/fit-summary identities are separate. -/
theorem conditional_kernel (P : Measure Ω) [IsProbabilityMeasure P]
    (m : L → ℕ) (hm : ∀ r, 0 < m r) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L)
    (hE : 0 < dimension (E m rep x l)) (hH : 0 < dimension (H m rep x l))
    (t : ℝ) (ht : 0 < t) (u : L → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (ε : Ω → Obs m rep → ℝ) (hmε : Measurable ε) (hε : HasGaussianLaw ε P)
    (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (hcov : covarianceMatrix ε P=trueCovariance m rep x l t u tau)
    (beta : Unit ⊕ Unit → ℝ)
    (scale : ((Obs m rep → ℝ) × ℝ × ℝ) → ℝ) (hscale : Measurable scale) :
    let y := fun ω ↦ BalancedFixedSpace.design (within m rep x) *ᵥ beta+ε ω
    let q := GaussianTwoBlockMarks.summary (E m rep x l) (H m rep x l)
    (P.map (fun ω ↦ (q (y ω),(scale (q (y ω)))⁻¹ • (R m rep x *ᵥ y ω)))).IsCondKernel
      (GaussianTwoBlockMarks.markKernel (E m rep x l) (H m rep x l) scale hscale) := by
  dsimp only
  letI : Nonempty (Fin (dimension (E m rep x l))) := ⟨⟨0,hE⟩⟩
  letI : Nonempty (Fin (dimension (H m rep x l))) := ⟨⟨0,hH⟩⟩
  have he := E_projector m rep x l
  have hh := H_projector m hm rep hrep x hx l
  have hc := covariance_actions m hm rep hrep x hx hx2 l t u tau
  have hmu := mean_annihilated m hm rep hrep x hx l
  have ha : 0 < t+tau*slopeScale m rep x l :=
    ht.trans_le (le_add_of_nonneg_right (mul_nonneg htau (slopeScale_positive m hm rep x hx2 l).le))
  rw [decomposition m rep x l]
  apply GaussianTwoBlockMarks.conditional_kernel P _ _ he.1 he.2 hh.1 hh.2
    (orthogonal m hm rep hrep x hx l) _ t ha ht _ _ _ ε hmε hε hmean
    (by rw [hcov]; exact hc.1) (by rw [hcov]; exact hc.2) scale hscale
  · rw [Matrix.mulVec_mulVec,hmu.1,Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec,hmu.2,Matrix.zero_mulVec]

/-- Both positivity conditions required by the displayed direction formula
are consequences of the original asymptotic design, on a derived tail. -/
theorem positive_dimensions_eventually [Nontrivial L]
    (m : ℕ → L → ℕ) (hm : ∀ n r, 0 < m n r) (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hmlim : ∀ r, Tendsto (fun n ↦ m n r) atTop atTop) (l : L) :
    ∀ᶠ n in atTop, 0 < dimension (E (m n) (3*s n) (profile (s n)) l) ∧
      0 < dimension (H (m n) (3*s n) (profile (s n)) l) := by
  have hh := OmittedSlopeGrowth.dimensions_growth m hm s hs hmlim l
  filter_upwards [Filter.tendsto_atTop.1 hh.1 1,Filter.tendsto_atTop.1 hh.2 1] with n he hh
  exact ⟨he,hh⟩
end OmittedSlopeConditional
end ResidualProcesses

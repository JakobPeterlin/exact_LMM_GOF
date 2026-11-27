import ResidualProcesses.REMLPrediction
import ResidualProcesses.MLREMLGeneralCalibration
import ResidualProcesses.DeterminantMonotone

/-! Lemma `lem:working-noise`: ML/REML noise-variance consistency under a
working covariance family. The family need not contain the true covariance;
it must contain a candidate `σ² I + Z G* Zᵀ` with `log det(I + Z G* Zᵀ/σ²) = o(n)`
and `E vᵀ C*⁻¹ v = o(n)` (condition (WC)). The random-design component `v`
need not be centred; for this lemma it need not even be independent of the
Gaussian errors. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace WorkingNoiseConsistency

open ProjectedLikelihood PredictionMatrices ProjectedMoments LikelihoodPrediction
  MLPrediction REMLProjected REMLPrediction GaussianMatrixTransforms

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

set_option linter.unusedSectionVars false

/-- Parallelogram bound for a positive semidefinite quadratic form. -/
theorem quadratic_add_le (B : Matrix ι ι ℝ) (hB : B.PosSemidef) (x y : ι → ℝ) :
    (x+y) ⬝ᵥ (B *ᵥ (x+y)) ≤ 2*(x ⬝ᵥ (B *ᵥ x))+2*(y ⬝ᵥ (B *ᵥ y)) := by
  have h := hB.dotProduct_mulVec_nonneg (x-y)
  simp only [star_trivial,Matrix.mulVec_sub,dotProduct_sub,sub_dotProduct] at h
  simp only [Matrix.mulVec_add,dotProduct_add,add_dotProduct]
  linarith

/-- The inverse of an absolute covariance `s I + Z G Zᵀ` is dominated by `s⁻¹ I`. -/
theorem inverse_quadratic_le (Z : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (hG : G.PosSemidef)
    (s : ℝ) (hs : 0 < s) (x : ι → ℝ) :
    x ⬝ᵥ ((covariance Z G s)⁻¹ *ᵥ x) ≤ s⁻¹*(x ⬝ᵥ x) := by
  have hC := covariance_posDef Z G s hG hs
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  set u := (covariance Z G s)⁻¹ *ᵥ x with hudef
  have hx : x=covariance Z G s *ᵥ u := by
    rw [hudef,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
  have hA := LMMOracle.contribution_posSemidef Z G hG
  have hq := hA.dotProduct_mulVec_nonneg u
  simp only [star_trivial] at hq
  have hcov : covariance Z G s *ᵥ u=s • u+(Z*G*Z.transpose) *ᵥ u := by
    rw [ProjectedLikelihood.covariance,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  set w := (Z*G*Z.transpose) *ᵥ u with hw
  have hsym : u ⬝ᵥ w=w ⬝ᵥ u := dotProduct_comm _ _
  have hww : 0 ≤ w ⬝ᵥ w := by
    simpa only [dotProduct,← pow_two] using Finset.sum_nonneg (fun i _ ↦ sq_nonneg (w i))
  rw [hx,hcov]
  simp only [smul_dotProduct,dotProduct_smul,add_dotProduct,dotProduct_add,smul_eq_mul]
  have hs' : s⁻¹*s=1 := inv_mul_cancel₀ hs.ne'
  have key : s*(u ⬝ᵥ u)+w ⬝ᵥ u ≤
      s⁻¹*(s*(s*(u ⬝ᵥ u))+s*(u ⬝ᵥ w)+(s*(w ⬝ᵥ u)+w ⬝ᵥ w)) := by
    have hexp : s⁻¹*(s*(s*(u ⬝ᵥ u))+s*(u ⬝ᵥ w)+(s*(w ⬝ᵥ u)+w ⬝ᵥ w))=
        s*(u ⬝ᵥ u)+2*(w ⬝ᵥ u)+s⁻¹*(w ⬝ᵥ w) := by
      rw [hsym]
      field_simp
      ring
    rw [hexp]
    have : 0 ≤ s⁻¹*(w ⬝ᵥ w) := mul_nonneg (inv_nonneg.mpr hs.le) hww
    have hwu : 0 ≤ w ⬝ᵥ u := by rw [← hsym]; exact hq
    linarith
  convert key using 2 <;> simp only [dotProduct_comm] <;> ring_nf

/-- Pointwise working-candidate bound: the structured candidate quadratic is at
most twice the covariance-standardised random-design energy plus twice the
Gaussian energy in the combined design space. -/
theorem working_candidate_bound (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Gs : Matrix κ κ ℝ)
    (hGs : Gs.PosSemidef) (σ : ℝ) (hσ : 0 < σ) (β : p → ℝ) (v ε : ι → ℝ)
    (hv : v ∈ LinearMap.range Z.mulVecLin) :
    structuredQuadratic Z X (covariance Z Gs (σ^2)) β (X *ᵥ β+v+σ • ε) ≤
      2*(v ⬝ᵥ ((covariance Z Gs (σ^2))⁻¹ *ᵥ v))+2*sqNorm (meanProjection Z X *ᵥ ε) := by
  have hC := covariance_posDef Z Gs (σ^2) hGs (sq_pos_of_pos hσ)
  have hSv : meanProjection Z X *ᵥ v=v := by
    obtain ⟨b,rfl⟩ := hv
    change meanProjection Z X *ᵥ (Z *ᵥ b)=Z *ᵥ b
    rw [Matrix.mulVec_mulVec,(mean_projection_fixes_design Z X).1]
  have hdiff : meanProjection Z X *ᵥ (X *ᵥ β+v+σ • ε-X *ᵥ β)=
      v+σ • (meanProjection Z X *ᵥ ε) := by
    rw [show X *ᵥ β+v+σ • ε-X *ᵥ β=v+σ • ε by abel,Matrix.mulVec_add,Matrix.mulVec_smul,hSv]
  unfold structuredQuadratic
  rw [hdiff]
  have h1 := quadratic_add_le _ hC.inv.posSemidef v (σ • (meanProjection Z X *ᵥ ε))
  have h2 := inverse_quadratic_le Z Gs hGs (σ^2) (sq_pos_of_pos hσ)
    (σ • (meanProjection Z X *ᵥ ε))
  have h3 : (σ^2)⁻¹*((σ • (meanProjection Z X *ᵥ ε)) ⬝ᵥ (σ • (meanProjection Z X *ᵥ ε)))=
      sqNorm (meanProjection Z X *ᵥ ε) := by
    have hww : (meanProjection Z X *ᵥ ε) ⬝ᵥ (meanProjection Z X *ᵥ ε)=
        sqNorm (meanProjection Z X *ᵥ ε) := by
      simp only [sqNorm,dotProduct,pow_two]
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hww]
    field_simp
  linarith

/-- The Gaussian energy in a projected space has expectation equal to the rank. -/
theorem projected_energy_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Matrix ι ι ℝ) (hS : S.transpose=S) (hi : S*S=S)
    (ε : Ω → ι → ℝ)
    (hlaw : IdentDistrib ε id P (RandomLMMKernels.standardNormalLaw ι)) :
    (∫ ω, sqNorm (S *ᵥ ε ω) ∂P)=(S.rank : ℝ) := by
  have hε i := (normal_vector_coordinate_law ε hlaw i).hasGaussianLaw.memLp_two
  have hm i : (∫ ω, ε ω i ∂P)=0 := by
    rw [(normal_vector_coordinate_law ε hlaw i).integral_eq,integral_id_gaussianReal]
  have h := candidate_quadratic_moment ε hε hm 1 S Matrix.PosDef.one
    (normal_vector_covariance ε hlaw) hS hi (by rw [Matrix.one_mul,Matrix.mul_one])
  rw [← h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [inv_one,Matrix.one_mulVec,sqNorm,dotProduct,pow_two]

theorem sqNorm_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Matrix ι ι ℝ) (ε : Ω → ι → ℝ)
    (hlaw : IdentDistrib ε id P (RandomLMMKernels.standardNormalLaw ι)) :
    Integrable (fun ω ↦ sqNorm (S *ᵥ ε ω)) P := by
  have hε i := (normal_vector_coordinate_law ε hlaw i).hasGaussianLaw.memLp_two
  have h := quadratic_integrable (fun ω ↦ S *ᵥ ε ω) (projected_coordinate_memLp ε hε S) 1
  convert h using 1
  funext ω
  simp only [Matrix.one_mulVec,sqNorm,dotProduct,pow_two]


/-- The normalised working-candidate quadratic is small in probability under
(WC); no centring of, or independence for, the random-design component is used. -/
theorem working_candidate_small {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (β : ℕ → Fin p → ℝ) (Gs : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (hGs : ∀ n, (Gs n).PosSemidef) (σ : ℝ) (hσ : 0 < σ)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (hrank : Tendsto (fun n ↦ ((meanProjection (Z n) (X n)).rank : ℝ)/ν n) atTop (𝓝 0))
    (v ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hv : ∀ n i, MemLp (fun ω ↦ v n ω i) 2 (P n))
    (hvspace : ∀ n ω, v n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hquad : Tendsto (fun n ↦ (∫ ω, v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω) ∂P n)/ν n)
      atTop (𝓝 0)) :
    StochasticBounds.Small P (fun n ω ↦
      structuredQuadratic (Z n) (X n) (covariance (Z n) (Gs n) (σ^2)) (β n)
        (X n *ᵥ β n+v n ω+σ • ε n ω)/ν n) := by
  let c := fun n ω ↦ structuredQuadratic (Z n) (X n) (covariance (Z n) (Gs n) (σ^2)) (β n)
        (X n *ᵥ β n+v n ω+σ • ε n ω)/ν n
  have hy n i : MemLp (fun ω ↦ (X n *ᵥ β n+v n ω+σ • ε n ω) i) 2 (P n) :=
    ((memLp_const ((X n *ᵥ β n) i)).add (hv n i)).add
      (((normal_vector_coordinate_law (ε n) (hlaw n) i).hasGaussianLaw.memLp_two).const_mul σ)
  have hcint n : Integrable (c n) (P n) :=
    (structured_quadratic_integrable (Z n) (X n) (covariance (Z n) (Gs n) (σ^2))
      (β n) (fun ω ↦ X n *ᵥ β n+v n ω+σ • ε n ω) (hy n)).div_const (ν n)
  have hcnonneg n ω : 0 ≤ c n ω := div_nonneg
    (structured_quadratic_nonneg (Z n) (X n) _
      (covariance_posDef (Z n) (Gs n) (σ^2) (hGs n) (sq_pos_of_pos hσ)) (β n) _) (hν n).le
  have hvq n : Integrable (fun ω ↦ v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω)) (P n) :=
    quadratic_integrable (v n) (hv n) _
  have hS n := mean_projection_symmetric (Z n) (X n)
  have hSi n := mean_projection_idempotent (Z n) (X n)
  have hbound n : (∫ ω, |c n ω| ∂P n) ≤
      2*((∫ ω, v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω) ∂P n)/ν n)+
        2*(((meanProjection (Z n) (X n)).rank : ℝ)/ν n) := by
    simp only [abs_of_nonneg (hcnonneg n _)]
    have hpt : ∀ ω, c n ω ≤
        (2*(v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω))+
          2*sqNorm (meanProjection (Z n) (X n) *ᵥ ε n ω))/ν n := by
      intro ω
      exact div_le_div_of_nonneg_right (working_candidate_bound (Z n) (X n) (Gs n) (hGs n) σ hσ
        (β n) (v n ω) (ε n ω) (hvspace n ω)) (hν n).le
    have hint2 : Integrable (fun ω ↦ (2*(v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω))+
          2*sqNorm (meanProjection (Z n) (X n) *ᵥ ε n ω))/ν n) (P n) :=
      (((hvq n).const_mul 2).add ((sqNorm_integrable (P n) _ (ε n) (hlaw n)).const_mul 2)).div_const _
    calc
      (∫ ω, c n ω ∂P n) ≤ ∫ ω, (2*(v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω))+
          2*sqNorm (meanProjection (Z n) (X n) *ᵥ ε n ω))/ν n ∂P n :=
        integral_mono (hcint n) hint2 hpt
      _ = _ := by
        rw [integral_div,integral_add ((hvq n).const_mul 2)
          ((sqNorm_integrable (P n) _ (ε n) (hlaw n)).const_mul 2),integral_const_mul,
          integral_const_mul,projected_energy_mean (P n) _ (hS n) (hSi n) (ε n) (hlaw n)]
        ring
  apply small_of_integral_abs P c hcint
  have hlim : Tendsto (fun n ↦ 2*((∫ ω, v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω) ∂P n)/ν n)+
      2*(((meanProjection (Z n) (X n)).rank : ℝ)/ν n)) atTop (𝓝 0) := by
    have hh := (hquad.const_mul 2).add (hrank.const_mul 2)
    simpa only [mul_zero,add_zero] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ integral_nonneg (fun _ ↦ abs_nonneg _)) hbound

set_option maxHeartbeats 1000000 in
/-- Lemma `lem:working-noise`, ML: approximate-global profiled ML noise-variance
consistency (and full realised-mean prediction consistency) when the working
family contains a candidate satisfying (WC). The true covariance need not be
in the family; `v` need not be centred or independent of the errors. -/
theorem ml_working_noise {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (β : ℕ → Fin p → ℝ) (Gs : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ : ℝ) (hσ : 0 < σ)
    (hGs : ∀ n, (Gs n).PosSemidef) (hX : ∀ n, Function.Injective (X n).mulVec)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hr : ∀ n, (Z n).rank+p < d n)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0))
    (v ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hv : ∀ n i, MemLp (fun ω ↦ v n ω i) 2 (P n))
    (hvspace : ∀ n ω, v n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hlogdet : Tendsto (fun n ↦
      Real.log (1+(σ^2)⁻¹ • (Z n*Gs n*(Z n).transpose)).det/(d n : ℝ)) atTop (𝓝 0))
    (hquad : Tendsto (fun n ↦
      (∫ ω, v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω) ∂P n)/(d n : ℝ)) atTop (𝓝 0))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (hcand : ∀ n, (⟨(σ^2,Gs n),sq_pos_of_pos hσ,hGs n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(d n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ profiledObjective (X n) (fittedCovariance (Z n) θ.val)
        (X n *ᵥ β n+v n ω+σ • ε n ω)) (fit n ω) (δ n ω)) :
    Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2) ∧
      StochasticBounds.Small P (fun n ω ↦
        sqNorm (fittedPrediction (Z n) (X n) (fit n ω).val
          (X n *ᵥ β n+v n ω+σ • ε n ω)-(X n *ᵥ β n+v n ω))/(d n : ℝ)) := by
  let y := fun n ω ↦ X n *ᵥ β n+v n ω+σ • ε n ω
  let μ := fun n ω ↦ X n *ᵥ β n+v n ω
  let S := fun n ↦ meanProjection (Z n) (X n)
  let C := fun n ω ↦ fittedCovariance (Z n) (fit n ω).val
  let t := fun n ω ↦ (fit n ω).val.val.1
  let b := fun n ω ↦ GLSProjections.estimator (X n) (C n ω) *ᵥ y n ω
  let a := fun n ω ↦ sqNorm (noiseProjection (Z n) (X n) *ᵥ y n ω)/(d n : ℝ)
  let candidate := fun n ω ↦ structuredQuadratic (Z n) (X n) (covariance (Z n) (Gs n) (σ^2))
    (β n) (y n ω)/(d n : ℝ)
  let D := fun n ↦ Real.log (1+(σ^2)⁻¹ • (Z n*Gs n*(Z n).transpose)).det/(d n : ℝ)
  let z := fun n ω ↦ D n+candidate n ω+δ n ω/(d n : ℝ)
  have hn n : (0 : ℝ)<d n := by exact_mod_cast hd n
  have hS := fun n ↦ mean_projection_symmetric (Z n) (X n)
  have hi := fun n ↦ mean_projection_idempotent (Z n) (X n)
  have hSrank := combined_rank_small d q p Z X hd hdlim hq
  have hD : StochasticBounds.Small P (fun n _ ↦ D n) :=
    ShrinkingProbabilityBounds.deterministic_small P D hlogdet
  have hcsmall : StochasticBounds.Small P candidate :=
    working_candidate_small P d q p Z X β Gs hGs σ hσ (fun n ↦ (d n : ℝ)) hn hSrank v ε hv
      hvspace hlaw hquad
  have hz : StochasticBounds.Small P z := StochasticBounds.small_add P _ _
    (StochasticBounds.small_add P _ _ hD hcsmall) hδ
  have hres := residual_energy_converges P d (fun n ↦ (hd n).ne') hdlim S hS hi ε hlaw hSrank
  have hscaled : Converges P
      (fun n ω ↦ σ^2*(sqNorm ((1-S n) *ᵥ ε n ω)/(d n : ℝ))) (σ^2) := by
    have hh := continuous_transfer P
      (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω)/(d n : ℝ)) 1 hres
      (fun x ↦ σ^2*x) (by fun_prop)
    simpa only [mul_one] using hh
  have ha : Converges P a (σ^2) := by
    apply small_congr_ae P _ _ hscaled
    intro n
    apply Eventually.of_forall
    intro ω
    dsimp [a,y,S]
    rw [projected_sample (Z n) (X n) (β n) (v n ω) (ε n ω) σ (hvspace n ω),sqNorm_smul]
    simp only [meanProjection, sub_sub_cancel]
    ring
  have hE n : ∀ᵐ ω ∂P n, 0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ y n ω) := by
    have hp := gaussian_projection_energy_positive (noiseProjection (Z n) (X n))
      (pure_error_nonzero (Z n) (X n) (hr n))
    have hpm : MeasurableSet {w : Fin (d n) → ℝ |
        0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ w)} :=
      measurableSet_lt measurable_const (by unfold sqNorm; fun_prop)
    have hpt : ∀ᵐ ω ∂P n, 0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ ε n ω) :=
      (hlaw n).symm.ae_snd hpm hp
    filter_upwards [hpt] with ω hω
    dsimp [y]
    rw [projected_sample (Z n) (X n) (β n) (v n ω) (ε n ω) σ (hvspace n ω),sqNorm_smul]
    exact mul_pos (sq_pos_of_pos hσ) hω
  have hgeom : ∀ n, ∀ᵐ ω ∂P n, (C n ω).PosDef ∧ 0 < t n ω ∧
      (C n ω-t n ω • 1).PosSemidef ∧ S n*(C n ω-t n ω • 1)=C n ω-t n ω • 1 ∧
      S n *ᵥ μ n ω=μ n ω := by
    intro n
    apply Eventually.of_forall
    intro ω
    refine ⟨covariance_posDef _ _ _ (fit n ω).val.property.2 (fit n ω).val.property.1,
      (fit n ω).val.property.1,?_,mean_projection_fixes_component _ _ _ _,
      mean_sample (Z n) (X n) (β n) (v n ω) (hvspace n ω)⟩
    simpa only [C,t,fittedCovariance,ProjectedLikelihood.covariance,add_sub_cancel_left,
      LMMOracle.contribution] using
      LMMOracle.contribution_posSemidef (Z n) (fit n ω).val.val.2 (fit n ω).val.property.2
  have hf : ∀ n, ∀ᵐ ω ∂P n, 0 < a n ω ∧
      Real.log (t n ω)+a n ω/t n ω+
        ((S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ b n ω)) ⬝ᵥ
          ((C n ω)⁻¹ *ᵥ (S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ b n ω))))/(d n : ℝ) ≤
        Real.log (σ^2)+a n ω/(σ^2)+z n ω := by
    intro n
    filter_upwards [hfit n,hE n] with ω hopt hpos
    have hbdd := objective_on_family_bounded (Z n) (X n) (y n ω) (hd n) hpos (F n)
    let θ₀ : F n := ⟨⟨(σ^2,Gs n),sq_pos_of_pos hσ,hGs n⟩,hcand n⟩
    have hcomp := approximate_global_comparison
      (fun θ : F n ↦ profiledObjective (X n) (fittedCovariance (Z n) θ.val) (y n ω))
      hbdd (fit n ω) θ₀ (δ n ω) hopt
    have hb := fitted_likelihood_comparison (Z n) (X n) (hX n) (fit n ω).val.val.2
      (Gs n) (t n ω) (σ^2) (δ n ω) (fit n ω).val.property.2 (hGs n)
      (fit n ω).val.property.1 (sq_pos_of_pos hσ) (y n ω) (β n) hcomp
    refine ⟨div_pos hpos (hn n),?_⟩
    have hdiv := div_le_div_of_nonneg_right hb (hn n).le
    simp only [Fintype.card_fin] at hdiv
    convert hdiv using 1 <;>
      dsimp [a,z,D,candidate,structuredQuadratic,S,C,b,μ,y,fittedCovariance] <;>
      field_simp [(hn n).ne'] <;> ring
  exact matrix_prediction_consistency P d p X S C b μ ε a t z (fun n ↦ (d n : ℝ)) σ hσ
    hn hS hi (fun n ↦ (mean_projection_fixes_design (Z n) (X n)).2) hlaw hSrank ha hz hgeom hf


set_option maxHeartbeats 1000000 in
/-- Lemma `lem:working-noise`, REML with orthonormal error contrasts: compression
cannot increase `log det(I + A*/σ²)` (`DeterminantMonotone.logdet_compression`),
so (WC) in the original dimension suffices. -/
theorem reml_working_noise {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q r : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (E : (n : ℕ) → Matrix (Fin (d n)) (Fin (r n)) ℝ)
    (hE : ∀ n, (E n).transpose*E n=1)
    (hspan : ∀ n, E n*(E n).transpose=GeneralProjection.residualMatrix (X n))
    (hdim : ∀ n, r n+p=d n) (hrpos : ∀ n, 0 < r n)
    (β : ℕ → Fin p → ℝ) (Gs : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ : ℝ) (hσ : 0 < σ)
    (hGs : ∀ n, (Gs n).PosSemidef) (hX : ∀ n, Function.Injective (X n).mulVec)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hr : ∀ n, (Z n).rank+p < d n)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0))
    (v ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hv : ∀ n i, MemLp (fun ω ↦ v n ω i) 2 (P n))
    (hvspace : ∀ n ω, v n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hlogdet : Tendsto (fun n ↦
      Real.log (1+(σ^2)⁻¹ • (Z n*Gs n*(Z n).transpose)).det/(d n : ℝ)) atTop (𝓝 0))
    (hquad : Tendsto (fun n ↦
      (∫ ω, v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω) ∂P n)/(d n : ℝ)) atTop (𝓝 0))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (hcand : ∀ n, (⟨(σ^2,Gs n),sq_pos_of_pos hσ,hGs n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(d n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ contrastObjective (E n) (fittedCovariance (Z n) θ.val)
        (X n *ᵥ β n+v n ω+σ • ε n ω)) (fit n ω) (δ n ω)) :
    Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2) ∧
      StochasticBounds.Small P (fun n ω ↦
        sqNorm (fittedPrediction (Z n) (X n) (fit n ω).val
          (X n *ᵥ β n+v n ω+σ • ε n ω)-(X n *ᵥ β n+v n ω))/(d n : ℝ)) := by
  let y := fun n ω ↦ X n *ᵥ β n+v n ω+σ • ε n ω
  let μ := fun n ω ↦ X n *ᵥ β n+v n ω
  let S := fun n ↦ meanProjection (Z n) (X n)
  let C := fun n ω ↦ fittedCovariance (Z n) (fit n ω).val
  let t := fun n ω ↦ (fit n ω).val.val.1
  let b := fun n ω ↦ GLSProjections.estimator (X n) (C n ω) *ᵥ y n ω
  let a := fun n ω ↦ sqNorm (noiseProjection (Z n) (X n) *ᵥ y n ω)/(r n : ℝ)
  let candidate := fun n ω ↦ structuredQuadratic (Z n) (X n) (covariance (Z n) (Gs n) (σ^2))
    (β n) (y n ω)/(r n : ℝ)
  let D := fun n ↦ Real.log (1+(σ^2)⁻¹ • (((E n).transpose*Z n)*Gs n*((E n).transpose*Z n).transpose)).det/(r n : ℝ)
  let z := fun n ω ↦ D n+candidate n ω+δ n ω/(r n : ℝ)
  have hn n : (0 : ℝ)<d n := by exact_mod_cast hd n
  have hν n : (0 : ℝ)<r n := by exact_mod_cast hrpos n
  have hratio := contrast_size_ratios d r p hd hdlim hdim
  have hS := fun n ↦ mean_projection_symmetric (Z n) (X n)
  have hi := fun n ↦ mean_projection_idempotent (Z n) (X n)
  have hSrankd := combined_rank_small d q p Z X hd hdlim hq
  have hSrank : Tendsto (fun n ↦ ((S n).rank : ℝ)/(r n : ℝ)) atTop (𝓝 0) := by
    have hh := hSrankd.mul hratio.2
    simp only [zero_mul] at hh
    convert hh using 1
    funext n
    dsimp [S]
    field_simp [(hn n).ne']
  -- Compressed log-determinant: nonnegative and bounded by the original one.
  have hDle n : D n ≤ (Real.log (1+(σ^2)⁻¹ • (Z n*Gs n*(Z n).transpose)).det/(d n : ℝ))*
      ((d n : ℝ)/(r n : ℝ)) := by
    have hc := DeterminantMonotone.logdet_compression (E n) (hE n) (Z n*Gs n*(Z n).transpose)
      (LMMOracle.contribution_posSemidef (Z n) (Gs n) (hGs n)) (σ^2) (sq_pos_of_pos hσ)
    have he : ((E n).transpose*Z n)*Gs n*((E n).transpose*Z n).transpose=
        (E n).transpose*(Z n*Gs n*(Z n).transpose)*E n := by
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    dsimp [D]
    rw [he]
    have hh := div_le_div_of_nonneg_right hc (hν n).le
    calc
      _ ≤ Real.log (1+(σ^2)⁻¹ • (Z n*Gs n*(Z n).transpose)).det/(r n : ℝ) := hh
      _ = _ := by field_simp [(hn n).ne']
  have hDnn n : 0 ≤ D n := by
    apply div_nonneg _ (hν n).le
    exact (LowRankDeterminant.logdet_rank_trace_bound
      (((E n).transpose*Z n)*Gs n*((E n).transpose*Z n).transpose)
      (LMMOracle.contribution_posSemidef ((E n).transpose*Z n) (Gs n) (hGs n)) (σ^2)
      (sq_pos_of_pos hσ)).1
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have hup := hlogdet.mul hratio.2
    simp only [zero_mul] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hDnn hDle
  have hD : StochasticBounds.Small P (fun n _ ↦ D n) :=
    ShrinkingProbabilityBounds.deterministic_small P D hDlim
  have hcd := working_candidate_small P d q p Z X β Gs hGs σ hσ (fun n ↦ (d n : ℝ)) hn hSrankd v ε hv
      hvspace hlaw hquad
  have hcsmall : StochasticBounds.Small P candidate :=
    rescale_small P (fun n ω ↦ structuredQuadratic (Z n) (X n) (covariance (Z n) (Gs n) (σ^2))
      (β n) (y n ω)) (fun n ↦ (d n : ℝ)) (fun n ↦ (r n : ℝ))
      (fun n ↦ (hn n).ne') (fun n ↦ (hν n).ne') hratio.2 hcd
  have hδr := rescale_small P δ (fun n ↦ (d n : ℝ)) (fun n ↦ (r n : ℝ))
    (fun n ↦ (hn n).ne') (fun n ↦ (hν n).ne') hratio.2 hδ
  have hz : StochasticBounds.Small P z := StochasticBounds.small_add P _ _
    (StochasticBounds.small_add P _ _ hD hcsmall) hδr
  have hres := residual_energy_converges P d (fun n ↦ (hd n).ne') hdlim S hS hi ε hlaw hSrankd
  have hresr : Converges P (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω)/(r n : ℝ)) 1 :=
    rescale_converges P (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω))
      (fun n ↦ (d n : ℝ)) (fun n ↦ (r n : ℝ)) 1
      (fun n ↦ (hn n).ne') (fun n ↦ (hν n).ne') hratio.2 hres
  have hscaled : Converges P
      (fun n ω ↦ σ^2*(sqNorm ((1-S n) *ᵥ ε n ω)/(r n : ℝ))) (σ^2) := by
    have hh := continuous_transfer P
      (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω)/(r n : ℝ)) 1 hresr
      (fun x ↦ σ^2*x) (by fun_prop)
    simpa only [mul_one] using hh
  have ha : Converges P a (σ^2) := by
    apply small_congr_ae P _ _ hscaled
    intro n
    apply Eventually.of_forall
    intro ω
    dsimp [a,y,S]
    rw [projected_sample (Z n) (X n) (β n) (v n ω) (ε n ω) σ (hvspace n ω),sqNorm_smul]
    simp only [meanProjection, sub_sub_cancel]
    ring
  have henergy n : ∀ᵐ ω ∂P n, 0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ y n ω) := by
    have hp := gaussian_projection_energy_positive (noiseProjection (Z n) (X n))
      (pure_error_nonzero (Z n) (X n) (hr n))
    have hpm : MeasurableSet {w : Fin (d n) → ℝ |
        0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ w)} :=
      measurableSet_lt measurable_const (by unfold sqNorm; fun_prop)
    have hpt : ∀ᵐ ω ∂P n, 0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ ε n ω) :=
      (hlaw n).symm.ae_snd hpm hp
    filter_upwards [hpt] with ω hω
    dsimp [y]
    rw [projected_sample (Z n) (X n) (β n) (v n ω) (ε n ω) σ (hvspace n ω),sqNorm_smul]
    exact mul_pos (sq_pos_of_pos hσ) hω
  have hgeom : ∀ n, ∀ᵐ ω ∂P n, (C n ω).PosDef ∧ 0 < t n ω ∧
      (C n ω-t n ω • 1).PosSemidef ∧ S n*(C n ω-t n ω • 1)=C n ω-t n ω • 1 ∧
      S n *ᵥ μ n ω=μ n ω := by
    intro n
    apply Eventually.of_forall
    intro ω
    refine ⟨covariance_posDef _ _ _ (fit n ω).val.property.2 (fit n ω).val.property.1,
      (fit n ω).val.property.1,?_,mean_projection_fixes_component _ _ _ _,
      mean_sample (Z n) (X n) (β n) (v n ω) (hvspace n ω)⟩
    simpa only [C,t,fittedCovariance,ProjectedLikelihood.covariance,add_sub_cancel_left,
      LMMOracle.contribution] using
      LMMOracle.contribution_posSemidef (Z n) (fit n ω).val.val.2 (fit n ω).val.property.2
  have hf : ∀ n, ∀ᵐ ω ∂P n, 0 < a n ω ∧
      Real.log (t n ω)+a n ω/t n ω+
        ((S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ b n ω)) ⬝ᵥ
          ((C n ω)⁻¹ *ᵥ (S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ b n ω))))/(r n : ℝ) ≤
        Real.log (σ^2)+a n ω/(σ^2)+z n ω := by
    intro n
    filter_upwards [hfit n,henergy n] with ω hopt hpos
    have hbdd := reml_objective_bounded_below (Z n) (X n) (E n) (hX n)
      (hE n) (hspan n) (y n ω) (by simpa only [Fintype.card_fin] using hν n) hpos (F n)
    let θ₀ : F n := ⟨⟨(σ^2,Gs n),sq_pos_of_pos hσ,hGs n⟩,hcand n⟩
    have hcomp := approximate_global_comparison
      (fun θ : F n ↦ contrastObjective (E n) (fittedCovariance (Z n) θ.val) (y n ω))
      hbdd (fit n ω) θ₀ (δ n ω) hopt
    have hb := reml_fitted_comparison (Z n) (X n) (E n) (hX n) (hE n) (hspan n) (fit n ω).val.val.2
      (Gs n) (t n ω) (σ^2) (δ n ω) (fit n ω).val.property.2 (hGs n)
      (fit n ω).val.property.1 (sq_pos_of_pos hσ) (y n ω) (β n) hcomp
    refine ⟨div_pos hpos (hν n),?_⟩
    have hdiv := div_le_div_of_nonneg_right hb (hν n).le
    simp only [Fintype.card_fin] at hdiv
    convert hdiv using 1 <;>
      dsimp [a,z,D,candidate,structuredQuadratic,S,C,b,μ,y,fittedCovariance] <;>
      field_simp [(hν n).ne'] <;> ring
  have hout := matrix_prediction_consistency P d p X S C b μ ε a t z (fun n ↦ (r n : ℝ)) σ hσ
    hν hS hi (fun n ↦ (mean_projection_fixes_design (Z n) (X n)).2) hlaw hSrank ha hz hgeom hf
  refine ⟨hout.1,?_⟩
  exact rescale_small P _ (fun n ↦ (r n : ℝ)) (fun n ↦ (d n : ℝ))
    (fun n ↦ (hν n).ne') (fun n ↦ (hn n).ne') hratio.1 hout.2

set_option maxHeartbeats 1000000 in
/-- Lemma `lem:working-noise` in its final form: ML (`restricted = false`) or
REML with the constructed orthonormal contrasts (`restricted = true`), no
finite-sample rank restriction (it is derived eventually from rank(Z)=o(n)). -/
theorem working_noise {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (β : ℕ → Fin p → ℝ) (Gs : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ : ℝ) (hσ : 0 < σ)
    (hGs : ∀ n, (Gs n).PosSemidef) (hX : ∀ n, Function.Injective (X n).mulVec)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0))
    (v ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hv : ∀ n i, MemLp (fun ω ↦ v n ω i) 2 (P n))
    (hvspace : ∀ n ω, v n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hlogdet : Tendsto (fun n ↦
      Real.log (1+(σ^2)⁻¹ • (Z n*Gs n*(Z n).transpose)).det/(d n : ℝ)) atTop (𝓝 0))
    (hquad : Tendsto (fun n ↦
      (∫ ω, v n ω ⬝ᵥ ((covariance (Z n) (Gs n) (σ^2))⁻¹ *ᵥ v n ω) ∂P n)/(d n : ℝ)) atTop (𝓝 0))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (hcand : ∀ n, (⟨(σ^2,Gs n),sq_pos_of_pos hσ,hGs n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ) (restricted : Bool)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(d n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ MLREMLGeneralCalibration.objective restricted (Z n) (X n)
        (X n *ᵥ β n+v n ω+σ • ε n ω) θ.val) (fit n ω) (δ n ω)) :
    Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2) ∧
      StochasticBounds.Small P (fun n ω ↦
        sqNorm (fittedPrediction (Z n) (X n) (fit n ω).val
          (X n *ᵥ β n+v n ω+σ • ε n ω)-(X n *ᵥ β n+v n ω))/(d n : ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_pure_error_dimension d q p Z hd hdlim hq)
  have hshift := tendsto_add_atTop_nat N
  have hδshift : StochasticBounds.Small (fun n ↦ P (n+N))
      (fun n ω ↦ δ (n+N) ω/(d (n+N) : ℝ)) := (small_shift_iff P _ N).mpr hδ
  have hlogshift := hlogdet.comp hshift
  have hquadshift := hquad.comp hshift
  cases restricted
  · have hh := ml_working_noise (fun n ↦ P (n+N))
      (fun n ↦ d (n+N)) (fun n ↦ q (n+N)) p (fun n ↦ Z (n+N)) (fun n ↦ X (n+N))
      (fun n ↦ β (n+N)) (fun n ↦ Gs (n+N)) σ hσ
      (fun n ↦ hGs (n+N)) (fun n ↦ hX (n+N)) (fun n ↦ hd (n+N)) (hdlim.comp hshift)
      (fun n ↦ hN (n+N) (Nat.le_add_left N n)) (hq.comp hshift)
      (fun n ↦ v (n+N)) (fun n ↦ ε (n+N))
      (fun n ↦ hv (n+N)) (fun n ↦ hvspace (n+N)) (fun n ↦ hlaw (n+N)) hlogshift hquadshift
      (fun n ↦ F (n+N)) (fun n ↦ hcand (n+N)) (fun n ↦ fit (n+N))
      (fun n ↦ δ (n+N)) hδshift (fun n ↦ hfit (n+N))
    exact ⟨(small_shift_iff P _ N).mp hh.1,(small_shift_iff P _ N).mp hh.2⟩
  · let r := fun n ↦ Module.finrank ℝ (ContrastBasis.contrastSpace (X (n+N)))
    have hdim n : r n+p=d (n+N) := by
      simpa only [Fintype.card_fin] using ContrastBasis.contrast_dimension (X (n+N)) (hX (n+N))
    have hpos n : 0 < r n := by
      have h := hdim n
      have hh := hN (n+N) (Nat.le_add_left N n)
      omega
    have hh := reml_working_noise (fun n ↦ P (n+N))
      (fun n ↦ d (n+N)) (fun n ↦ q (n+N)) r p (fun n ↦ Z (n+N)) (fun n ↦ X (n+N))
      (fun n ↦ ContrastBasis.contrastMatrix (X (n+N)))
      (fun n ↦ ContrastBasis.contrast_matrix_orthonormal (X (n+N)))
      (fun n ↦ ContrastBasis.contrast_matrix_spans (X (n+N))) hdim hpos
      (fun n ↦ β (n+N)) (fun n ↦ Gs (n+N)) σ hσ
      (fun n ↦ hGs (n+N)) (fun n ↦ hX (n+N)) (fun n ↦ hd (n+N)) (hdlim.comp hshift)
      (fun n ↦ hN (n+N) (Nat.le_add_left N n)) (hq.comp hshift)
      (fun n ↦ v (n+N)) (fun n ↦ ε (n+N))
      (fun n ↦ hv (n+N)) (fun n ↦ hvspace (n+N)) (fun n ↦ hlaw (n+N)) hlogshift hquadshift
      (fun n ↦ F (n+N)) (fun n ↦ hcand (n+N)) (fun n ↦ fit (n+N))
      (fun n ↦ δ (n+N)) hδshift (fun n ↦ hfit (n+N))
    exact ⟨(small_shift_iff P _ N).mp hh.1,(small_shift_iff P _ N).mp hh.2⟩

end WorkingNoiseConsistency
end ResidualProcesses

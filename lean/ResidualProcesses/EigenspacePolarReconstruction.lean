import ResidualProcesses.GaussianTwoEigenspaces
import ResidualProcesses.GaussianTwoBlockConditioning
import ResidualProcesses.OmittedSlopeSampling

/-! Exact reconstruction of a projected original data vector from its
observed energy and standardized Gaussian direction. -/
open Matrix MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace EigenspacePolarReconstruction
open OrthogonalBlockBasis GaussianEigenspaceSampling GaussianConditioning
open GaussianTwoBlockConditioning PredictionMatrices
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def coordinates (Q : Matrix I I ℝ) (lam : ℝ) (y : I → ℝ) :=
  WithLp.toLp 2 (standardized Q lam *ᵥ y)

theorem coordinates_measurable (Q : Matrix I I ℝ) (lam : ℝ) :
    Measurable (coordinates Q lam) := by unfold coordinates; fun_prop

/-- The standardized native coordinate vector has Euclidean standard
Gaussian law, including its full joint distribution. -/
theorem coordinates_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ε : Ω → I → ℝ)
    (hmε : Measurable ε) (hε : HasGaussianLaw ε P) (hmean : ∀ i, (∫ ω, ε ω i ∂P)=0)
    (Q : Matrix I I ℝ) (hq : Q.transpose=Q) (hqi : Q*Q=Q)
    (a : ℝ) (ha : 0 < a) (hc : GaussianMatrixTransforms.covarianceMatrix ε P*Q=a • Q) :
    HasLaw (fun ω ↦ coordinates Q a (ε ω)) (stdGaussian (EuclideanSpace ℝ (Fin (dimension Q)))) P := by
  have hl := (standardized_law P ε hmε hε hmean Q hq hqi a ha hc).symm.hasLaw HasLaw.id
  have ht : HasLaw (WithLp.toLp 2) (stdGaussian (EuclideanSpace ℝ (Fin (dimension Q))))
      (RandomLMMKernels.standardNormalLaw (Fin (dimension Q))) := ⟨(by fun_prop),map_pi_eq_stdGaussian⟩
  exact ht.comp hl

/-- Its observed projection energy is its eigenvalue times coordinate
norm squared, as an exact identity on the original data vector. -/
theorem energy (Q : Matrix I I ℝ) (hq : Q.transpose=Q) (hqi : Q*Q=Q)
    (a : ℝ) (ha : 0 < a) (y : I → ℝ) :
    sqNorm (Q *ᵥ y)=a*‖coordinates Q a y‖^2 := by
  rw [OmittedSlopeSampling.projection_energy Q hq hqi,coordinate_energy Q a ha,
    EuclideanSpace.real_norm_sq_eq]
  rfl

/-- At a nonzero coordinate vector the actual projected response equals
its observed length times the constructed unit direction. -/
theorem reconstruction (Q : Matrix I I ℝ) (hq : Q.transpose=Q) (hqi : Q*Q=Q)
    [Nonempty (Fin (dimension Q))] (a : ℝ) (ha : 0 < a) (y : I → ℝ)
    (hz : coordinates Q a y≠0) :
    Q *ᵥ y=Real.sqrt (sqNorm (Q *ᵥ y)) • (basis Q *ᵥ (polar (coordinates Q a y)).2.1.ofLp) := by
  let z := coordinates Q a y
  have hn : nonzeroVersion z=(⟨z,by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hz⟩ : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (dimension Q))))) :=
    nonzero_version_coe ⟨z,by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hz⟩
  have hd : (polar z).2.1=‖z‖⁻¹ • z := by
    dsimp only [polar,radiusDirection]
    rw [hn,homeomorphUnitSphereProd_apply_fst_coe]
  have he : sqNorm (Q *ᵥ y)=(Real.sqrt a*‖z‖)^2 := by
    rw [energy Q hq hqi a ha,mul_pow,Real.sq_sqrt ha.le]
  have hb : basis Q *ᵥ z.ofLp=(Real.sqrt a)⁻¹ • (Q *ᵥ y) := by
    change basis Q *ᵥ (standardized Q a *ᵥ y)=_
    rw [standardized,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,basis_spans Q hq hqi]
  change Q *ᵥ y=Real.sqrt (sqNorm (Q *ᵥ y)) • (basis Q *ᵥ (polar z).2.1.ofLp)
  rw [he,Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),hd,
    WithLp.ofLp_smul,Matrix.mulVec_smul,hb,smul_smul,smul_smul]
  have hp : Real.sqrt a≠0 := (Real.sqrt_pos.mpr ha).ne'
  have hzn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  have hc : Real.sqrt a*‖z‖*‖z‖⁻¹*(Real.sqrt a)⁻¹=1 := by field_simp
  rw [hc,one_smul]

/-- The polar radius is the actual coordinate norm away from the null origin. -/
theorem radius_eq_norm {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : EuclideanSpace ℝ ι) (hz : z≠0) : (polar z).1.1=‖z‖ := by
  have hn := nonzero_version_coe (⟨z,by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hz⟩ : ({0}ᶜ : Set (EuclideanSpace ℝ ι)))
  dsimp only [polar,radiusDirection]
  rw [hn,homeomorphUnitSphereProd_apply_snd_coe]

/-- Original Gaussian coordinates are nonzero almost surely once their
native subspace has positive dimension. -/
theorem coordinates_nonzero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Matrix I I ℝ) [Nonempty (Fin (dimension Q))] (a : ℝ) (ε : Ω → I → ℝ)
    (hl : HasLaw (fun ω ↦ coordinates Q a (ε ω)) (stdGaussian (EuclideanSpace ℝ (Fin (dimension Q)))) P) :
    ∀ᵐ ω ∂P, coordinates Q a (ε ω)≠0 := by
  have hn : NullSingletonClass (stdGaussian (EuclideanSpace ℝ (Fin (dimension Q)))) := by
    rw [GaussianPolar.stdGaussian_withDensity]
    infer_instance
  apply (hl.ae_iff (p := fun z ↦ z≠0) (by fun_prop)).mpr
  apply mem_ae_iff.mpr
  simpa using hn.measure_singleton 0
end EigenspacePolarReconstruction
end ResidualProcesses

import ResidualProcesses.ScalarFOCSampling
import ResidualProcesses.BalancedOneLevelConsistency
import ResidualProcesses.WeightedGaussianEnergy

/-! Theorem `thm:omitted-crossed-power`, estimator assertions under (OC):
every global Gaussian ML or REML fit of the row random intercept with fixed
columns 1,x has alpha-hat = mean, beta-hat = OLS, sigma-hat^2-(sigma^2+tau_n^2)
-> 0, u-hat -> u, and an interior fit with probability tending to one. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFOCFit
open BalancedCrossedCounts RepeatedProfileDesign ScalarFOCGeometry ScalarFOCSampling
open GaussianEigenspaceSampling GaussianMatrixTransforms OrthogonalBlockBasis PredictionMatrices
open RandomLMMKernels StochasticBounds LikelihoodPrediction BoundaryLikelihood
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The scalar optimizer squeezes the noise estimate and is unpooled with
the explicit formulas whenever the factor ratio exceeds the error ratio. -/
theorem estimate_bounds (d e S T : ℝ) (hd : 0 < d) (he : 0 < e) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    T/(d+e) ≤ (estimate d e S T).2 ∧ (estimate d e S T).2 ≤ T/e ∧
      (T/e < S/d → estimate d e S T=(S/d,T/e)) ∧
      (estimate d e S T=(S/d,T/e) ∨ (S/d < T/e ∧ (estimate d e S T).1=(estimate d e S T).2)) := by
  by_cases hc : S/d < T/e
  · have hE : estimate d e S T=((S+T)/(d+e),(S+T)/(d+e)) := by unfold estimate; simp only [hc, ite_true]
    rw [hE]
    have h1 : e*S < d*T := by
      have := (div_lt_div_iff₀ hd he).mp hc
      linarith
    refine ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),?_,
      fun h ↦ absurd (h.trans hc) (lt_irrefl _),Or.inr ⟨hc,rfl⟩⟩
    change (S+T)/(d+e) ≤ T/e
    rw [div_le_div_iff₀ (by positivity) he]
    nlinarith
  · have hE : estimate d e S T=(S/d,T/e) := by unfold estimate; simp only [hc, ite_false]
    rw [hE]
    exact ⟨div_le_div_of_nonneg_left hT he (by linarith),le_rfl,fun _ ↦ rfl,Or.inl rfl⟩

/-- Fixed-design part: GLS equals OLS at every feasible working fit, i.e.
alpha-hat is the grand mean and beta-hat is the OLS slope. -/
theorem gls_ols (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (t lam : ℝ) (ht : 0 < t) (hlam : t ≤ lam)
    (y : OObs m s → ℝ) :
    ScalarFRankLaw.coefficients (rows m) s t (fun _ ↦ lam) y (Sum.inl ())=
        (∑ i, y i)/(Fintype.card (OObs m s) : ℝ) ∧
      ScalarFRankLaw.coefficients (rows m) s t (fun _ ↦ lam) y (Sum.inr ())=
        (∑ i, profile s i.2*y i)/(∑ i : OObs m s, (profile s i.2)^2) := by
  unfold ScalarFRankLaw.coefficients
  rw [OmittedSlopeGLS.repeated_estimator_eq_ols (rows m) (fun _ ↦ hm) s hs () t ht (fun _ ↦ lam)
    (fun _ ↦ hlam),RepeatedProfileOLS.estimator (rows m) (fun _ ↦ hm) (3*s) (by omega) (profile s)
    (sum_profile s) (OmittedSlopeGeometry.repeated_energy_positive s hs) ()]
  constructor
  · simp only [Matrix.mulVec,dotProduct,RepeatedProfileOLS.averages,Sum.elim_inl]
    rw [Finset.sum_congr rfl (fun i _ ↦ by ring : ∀ i ∈ (univ : Finset (OObs m s)),
      1/(Fintype.card (OObs m s) : ℝ)*y i=y i/(Fintype.card (OObs m s) : ℝ)),← Finset.sum_div]
  · simp only [Matrix.mulVec,dotProduct,RepeatedProfileOLS.averages,Sum.elim_inr,
      ← RepeatedProfileOLS.column_energy]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Real dimension formulas of the (OC) blocks. -/
theorem dims (m s : ℕ) (hm : 2 ≤ m) (hs : 0 < s) :
    (dimension (rowBlock m s) : ℝ)=(m : ℝ)-1 ∧
    (dimension (E m s) : ℝ)=3*(s : ℝ)-2 ∧
    (dimension (H m s) : ℝ)=((m : ℝ)-1)*(3*(s : ℝ)-1) ∧
    (dimension (errorBlock m s) : ℝ)=(3*(s : ℝ)-2)+((m : ℝ)-1)*(3*(s : ℝ)-1) := by
  have hm0 : 0 < m := by omega
  have h1 := rowBlock_dimension m s hm0 hs
  have h2 := E_dimension m s hm0 hs
  have h3 := H_dimension m s hm0 hs
  have h4 := errorBlock_dimension m s hm0 hs
  have hm1 : 1 ≤ m := by omega
  have hs3 : 1 ≤ 3*s := by omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [h1,Nat.cast_sub hm1]; simp
  · have : (dimension (E m s) : ℝ)+2=3*(s : ℝ) := by exact_mod_cast h2
    linarith
  · have h3' : dimension (H m s)=(m-1)*(3*s-1) := by omega
    rw [h3',Nat.cast_mul,Nat.cast_sub hm1,Nat.cast_sub hs3]
    push_cast; ring
  · have : (dimension (errorBlock m s) : ℝ)+1+m=(m : ℝ)*(3*s) := by exact_mod_cast h4
    nlinarith

/-- Every actual global ML/REML fit is almost surely the explicit scalar
optimizer of the row and error energies, with the actual degree offsets. -/
theorem fit_identification (P : Measure Ω) [IsProbabilityMeasure P]
    (m s : ℕ) (hm : 2 ≤ m) (hs : 0 < s)
    (t u tau : ℝ) (ht : 0 < t) (hu : 0 ≤ u) (htau : 0 ≤ tau)
    (e : Ω → OObs m s → ℝ) (hme : Measurable e) (he : HasGaussianLaw e P)
    (hmean : ∀ i, (∫ ω, e ω i ∂P)=0)
    (hcov : covarianceMatrix e P=ocCovariance m s t u tau) (β : Unit ⊕ Unit → ℝ)
    (fitt fitL : Ω → ℝ) (hft : ∀ ω, 0 < fitt ω) (hfeasible : ∀ ω, fitt ω ≤ fitL ω)
    (restricted : Bool)
    (hfit : ∀ᵐ ω ∂P, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted m (3*s) (slopeColumn m s) (fitt ω) (fitL ω)
        (design m s *ᵥ β+e ω) ≤
      BalancedOneLevelConsistency.objective restricted m (3*s) (slopeColumn m s) b a
        (design m s *ᵥ β+e ω)) :
    ∀ᵐ ω ∂P, (fitL ω,fitt ω)=estimate (((m-1 : ℕ) : ℝ)+(if restricted then 0 else 1))
      ((dimension (errorBlock m s) : ℝ)+(if restricted then 0 else 1))
      (BalancedCrossedLikelihood.factorEnergy (rows m) (3*s) (slopeColumn m s) (design m s *ᵥ β+e ω) ())
      (BalancedCrossedLikelihood.errorEnergy (rows m) (3*s) (slopeColumn m s) (design m s *ᵥ β+e ω)) := by
  have hm0 : 0 < m := by omega
  obtain ⟨hU,hEb,hHb,hS,hT⟩ := sampling m s hm0 hs P t u tau ht hu htau e hme he hmean hcov β
  have hdU : 0 < dimension (rowBlock m s) := by rw [rowBlock_dimension m s hm0 hs]; omega
  have hdH : 0 < dimension (H m s) := by
    have h3 := H_dimension m s hm0 hs
    have : 0 < (m-1)*(3*s-1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hposU := PooledGlobalConsistency.gaussian_energy_positive P _ hdU _ hU
  have hposH := PooledGlobalConsistency.gaussian_energy_positive P _ hdH _ hHb
  have hr : 0 < BalancedCrossedLikelihood.errorDegrees (rows m) (3*s) (slopeColumn m s) := by
    have h4 := errorBlock_dimension m s hm0 hs
    change 0 < dimension (errorBlock m s)
    have : m+2 ≤ m*(3*s) := by nlinarith
    omega
  filter_upwards [hposU,hposH,hfit] with ω h1 h2 hω
  have hlU : 0 < t+3*(s : ℝ)*u := by positivity
  have hlE : 0 < t+tau*m := by positivity
  have hSpos : 0 < BalancedCrossedLikelihood.factorEnergy (rows m) (3*s) (slopeColumn m s)
      (design m s *ᵥ β+e ω) () := by
    rw [hS ω]; exact mul_pos hlU h1
  have hTpos : 0 < BalancedCrossedLikelihood.errorEnergy (rows m) (3*s) (slopeColumn m s)
      (design m s *ᵥ β+e ω) := by
    rw [hT ω]
    have := sqNorm_nonneg (standardized (E m s) (t+tau*m) *ᵥ e ω)
    have := mul_pos ht h2
    nlinarith
  have hX := slope_orth m s ()
  have hXi := design_injective m s hm0 hs
  cases restricted
  · have h := BalancedOneLevelLikelihood.ml_global_optimizer m hm (3*s) (by omega) (slopeColumn m s)
      hX hXi hr (fitt ω) (fitL ω) (hft ω) (hfeasible ω) _ hSpos hTpos (by
        intro a b hb hab
        have := hω a b hb hab
        simpa [BalancedOneLevelConsistency.objective] using this)
    simp only [Bool.false_eq_true,ite_false]
    rw [Fintype.card_unit,Nat.cast_one] at h
    exact h
  · have h := BalancedOneLevelLikelihood.reml_global_optimizer m hm (3*s) (by omega) (slopeColumn m s)
      hX hr (fitt ω) (fitL ω) (hft ω) (hfeasible ω) _ hSpos hTpos (by
        intro a b hb hab
        have := hω a b hb hab
        simpa [BalancedOneLevelConsistency.objective] using this)
    simp only [ite_true,add_zero]
    exact h

/-- Error energy over any degree normalization (dE+dH+c), c ≤ m+1,
concentrates at the moving pseudo-variance sigma^2+tau_n^2. Diverging
column-block eigenvalues t+m tau_n are allowed. -/
theorem ratio_small (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m s : ℕ → ℕ) (hm : ∀ n, 2 ≤ m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t : ℝ) (ht : 0 < t) (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K)
    (hupper : ∀ n, tau n ≤ K)
    (dE dH : ℕ → ℕ) (hdE : ∀ n, (dE n : ℝ)=3*(s n : ℝ)-2)
    (hdH : ∀ n, (dH n : ℝ)=((m n : ℝ)-1)*(3*(s n : ℝ)-1))
    (zE : (n : ℕ) → Ω → Fin (dE n) → ℝ) (zH : (n : ℕ) → Ω → Fin (dH n) → ℝ)
    (hzE : ∀ n, IdentDistrib (zE n) id (P n) (standardNormalLaw (Fin (dE n))))
    (hzH : ∀ n, IdentDistrib (zH n) id (P n) (standardNormalLaw (Fin (dH n))))
    (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hcm : ∀ n, c n ≤ m n+1) :
    Small P (fun n ω ↦ ((t+tau n*m n)*sqNorm (zE n ω)+t*sqNorm (zH n ω))/
      ((dE n : ℝ)+dH n+c n)-(t+tau n)) := by
  have hmR n : (2 : ℝ) ≤ m n := by exact_mod_cast hm n
  have hsR n : (1 : ℝ) ≤ s n := by exact_mod_cast hs n
  let D := fun n ↦ (dE n : ℝ)+dH n+c n
  have hdHpos n : (m n : ℝ)-1 ≤ dH n := by
    rw [hdH n]; nlinarith [hmR n,hsR n]
  have hDH n : (dH n : ℝ) ≤ D n := by
    have := hdE n; have := hc0 n; dsimp only [D]; nlinarith [hsR n]
  have hDpos n : 0 < D n := by linarith [hdHpos n,hDH n,hmR n]
  let lE := fun n ↦ t+tau n*m n
  -- divergence of the two dimensions
  have hdElim : Tendsto dE atTop atTop := by
    have h : Tendsto (fun n ↦ 3*(s n : ℝ)-2) atTop atTop := by
      have := (tendsto_natCast_atTop_atTop.comp hslim).const_mul_atTop (show (0 : ℝ) < 3 by norm_num)
      exact tendsto_atTop_add_const_right _ (-2) this
    exact (tendsto_natCast_atTop_iff (R := ℝ)).mp (h.congr (fun n ↦ (hdE n).symm))
  have hdHlim : Tendsto dH atTop atTop := by
    have h : Tendsto (fun n ↦ (m n : ℝ)-1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.comp hmlim)
    exact (tendsto_natCast_atTop_iff (R := ℝ)).mp (tendsto_atTop_mono hdHpos h)
  -- centered energy pieces
  have h1 := WeightedGaussianEnergy.centered_energy P dE hdElim zE hzE (fun n ↦ lE n/D n) (t+2*K) (by
    intro n
    have hl : 0 ≤ lE n := by dsimp only [lE]; have := htau n; positivity
    rw [abs_of_nonneg (by have := hDpos n; positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (hDpos n)]
    have hE1 : (dE n : ℝ) ≤ 3*(s n : ℝ)-1 := by rw [hdE n]; linarith
    have hlE : lE n ≤ (t+2*K)*((m n : ℝ)-1) := by
      dsimp only [lE]
      have := hupper n; have := htau n
      nlinarith [hmR n]
    have hDH' := hDH n
    rw [hdH n] at hDH'
    have hdE0 : (0 : ℝ) ≤ dE n := Nat.cast_nonneg _
    calc lE n*(dE n : ℝ) ≤ (t+2*K)*((m n : ℝ)-1)*(3*(s n : ℝ)-1) := by
          have := mul_le_mul hlE hE1 hdE0 (by nlinarith [hmR n])
          linarith
      _ ≤ (t+2*K)*D n := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hDH' (by positivity))
  have h2 := WeightedGaussianEnergy.centered_energy P dH hdHlim zH hzH (fun n ↦ t/D n) t (by
    intro n
    rw [abs_of_nonneg (by have := hDpos n; positivity),div_mul_eq_mul_div,div_le_iff₀ (hDpos n)]
    exact mul_le_mul_of_nonneg_left (hDH n) ht.le)
  -- deterministic remainder
  have hR : Small P (fun n (_ : Ω) ↦ (lE n*dE n+t*dH n)/D n-(t+tau n)) := by
    apply ShrinkingProbabilityBounds.deterministic_small
    have hbound n : |(lE n*dE n+t*dH n)/D n-(t+tau n)| ≤ 3*(t+2*K)/(3*(s n : ℝ)-1) := by
      have hD := hDpos n
      have he : (lE n*dE n+t*dH n)/D n-(t+tau n)=(-t*c n+tau n*(1-m n-c n))/D n := by
        field_simp
        dsimp only [lE,D]
        rw [hdE n,hdH n]
        ring
      rw [he,abs_div,abs_of_pos hD,div_le_div_iff₀ hD (by linarith [hsR n])]
      have hnum : |(-t*c n+tau n*(1-m n-c n))| ≤ (t+2*K)*((m n : ℝ)+1) := by
        have := hc0 n; have := hcm n; have := htau n; have := hupper n
        rw [abs_le]; constructor <;> nlinarith [hmR n]
      have hDlow : ((m n : ℝ)-1)*(3*(s n : ℝ)-1) ≤ D n := by rw [← hdH n]; exact hDH n
      have hm3 : (m n : ℝ)+1 ≤ 3*((m n : ℝ)-1) := by linarith [hmR n]
      calc |(-t*c n+tau n*(1-m n-c n))| * (3*(s n : ℝ)-1)
          ≤ (t+2*K)*((m n : ℝ)+1)*(3*(s n : ℝ)-1) :=
            mul_le_mul_of_nonneg_right hnum (by linarith [hsR n])
        _ ≤ (t+2*K)*(3*((m n : ℝ)-1))*(3*(s n : ℝ)-1) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith [hsR n])
            exact mul_le_mul_of_nonneg_left hm3 (by positivity)
        _ = 3*(t+2*K)*(((m n : ℝ)-1)*(3*(s n : ℝ)-1)) := by ring
        _ ≤ 3*(t+2*K)*D n := mul_le_mul_of_nonneg_left hDlow (by positivity)
    have hlim : Tendsto (fun n ↦ 3*(t+2*K)/(3*(s n : ℝ)-1)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      have := (tendsto_natCast_atTop_atTop.comp hslim).const_mul_atTop (show (0 : ℝ) < 3 by norm_num)
      exact tendsto_atTop_add_const_right _ (-1) this
    exact squeeze_zero_norm hbound hlim
  have htot := small_add P _ _ (small_add P _ _ h1 h2) hR
  convert htot using 1
  funext n ω
  dsimp only [lE,D]
  field_simp
  ring

/-- Estimator limits on a tail where every row count is at least two. -/
theorem estimator_limits_tail (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m s : ℕ → ℕ) (hm : ∀ n, 2 ≤ m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω)) :
    Small P (fun n ω ↦ fitt n ω-(t+tau n)) ∧
    Converges P (fun n ω ↦ (fitL n ω-fitt n ω)/(3*(s n : ℝ))) u ∧
    (0 < u → Tendsto (fun n ↦ P n {ω | fitL n ω ≤ fitt n ω}) atTop (𝓝 0)) := by
  have hm0 n : 0 < m n := by have := hm n; omega
  have hmR n : (2 : ℝ) ≤ m n := by exact_mod_cast hm n
  have hsR n : (1 : ℝ) ≤ s n := by exact_mod_cast hs n
  let δ : ℝ := if restricted then 0 else 1
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; split_ifs <;> norm_num
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; split_ifs <;> norm_num
  let d := fun n ↦ (((m n-1 : ℕ) : ℝ))+δ
  let eD := fun n ↦ (dimension (errorBlock (m n) (s n)) : ℝ)+δ
  have hd n : d n=(m n : ℝ)-1+δ := by
    dsimp only [d]; rw [Nat.cast_sub (by have := hm n; omega)]; simp
  have hdims n := dims (m n) (s n) (hm n) (hs n)
  let lU := fun n ↦ t+3*(s n : ℝ)*u
  let lE := fun n ↦ t+tau n*(m n)
  have hsamp n := sampling (m n) (s n) (hm0 n) (hs n) (P n) t u (tau n) ht hu (htau n) (e n) (hme n)
    (he n) (hmean n) (hcov n) (β n)
  let y := fun n ω ↦ design (m n) (s n) *ᵥ β n+e n ω
  let zU := fun n ω ↦ standardized (rowBlock (m n) (s n)) (lU n) *ᵥ e n ω
  let zE := fun n ω ↦ standardized (E (m n) (s n)) (lE n) *ᵥ e n ω
  let zH := fun n ω ↦ standardized (H (m n) (s n)) t *ᵥ e n ω
  let S := fun n ω ↦ lU n*sqNorm (zU n ω)
  let T := fun n ω ↦ lE n*sqNorm (zE n ω)+t*sqNorm (zH n ω)
  have hS n ω : BalancedCrossedLikelihood.factorEnergy (rows (m n)) (3*s n) (slopeColumn (m n) (s n))
      (y n ω) ()=S n ω := by
    have h := hsamp n
    dsimp only at h
    exact h.2.2.2.1 ω
  have hT n ω : BalancedCrossedLikelihood.errorEnergy (rows (m n)) (3*s n) (slopeColumn (m n) (s n))
      (y n ω)=T n ω := by
    have h := hsamp n
    dsimp only at h
    exact h.2.2.2.2 ω
  have hid n : ∀ᵐ ω ∂P n, (fitL n ω,fitt n ω)=estimate (d n) (eD n) (S n ω) (T n ω) := by
    have h := fit_identification (P n) (m n) (s n) (hm n) (hs n) t u (tau n) ht hu (htau n) (e n)
      (hme n) (he n) (hmean n) (hcov n) (β n) (fitt n) (fitL n) (hft n) (hfeasible n) restricted (hfit n)
    filter_upwards [h] with ω hω
    rw [hω]
    exact congrArg₂ _ (hS n ω) (hT n ω)
  have hdpos n : 0 < d n := by rw [hd n]; linarith [hmR n]
  have heDpos n : 0 < eD n := by
    dsimp only [eD]; rw [(hdims n).2.2.2]; nlinarith [hmR n,hsR n]
  have hSnn n ω : 0 ≤ S n ω := by
    dsimp only [S,lU]; have := sqNorm_nonneg (zU n ω); positivity
  have hTnn n ω : 0 ≤ T n ω := by
    dsimp only [T,lE]; have := sqNorm_nonneg (zE n ω); have := sqNorm_nonneg (zH n ω)
    have := htau n; positivity
  -- dimension-indexed standard normal vectors (rewriting by the dimension formulas)
  have hTe : Small P (fun n ω ↦ T n ω/eD n-(t+tau n)) := by
    have h := ratio_small P m s hm hs hmlim hslim t ht tau htau K hK hupper
      (fun n ↦ dimension (E (m n) (s n))) (fun n ↦ dimension (H (m n) (s n)))
      (fun n ↦ (hdims n).2.1) (fun n ↦ (hdims n).2.2.1) zE zH (fun n ↦ (hsamp n).2.1)
      (fun n ↦ (hsamp n).2.2.1) (fun _ ↦ δ) (fun _ ↦ hδ0) (fun n ↦ by linarith [hmR n])
    convert h using 3 with n ω
    dsimp only [eD,T,lE]
    rw [(hdims n).2.2.2,(hdims n).2.1,(hdims n).2.2.1]
  have hTde : Small P (fun n ω ↦ T n ω/(d n+eD n)-(t+tau n)) := by
    have h := ratio_small P m s hm hs hmlim hslim t ht tau htau K hK hupper
      (fun n ↦ dimension (E (m n) (s n))) (fun n ↦ dimension (H (m n) (s n)))
      (fun n ↦ (hdims n).2.1) (fun n ↦ (hdims n).2.2.1) zE zH (fun n ↦ (hsamp n).2.1)
      (fun n ↦ (hsamp n).2.2.1) (fun n ↦ (m n : ℝ)-1+2*δ) (fun n ↦ by linarith [hmR n])
      (fun n ↦ by linarith [hmR n])
    convert h using 3 with n ω
    dsimp only [eD,T,lE]
    rw [hd n,(hdims n).2.2.2,(hdims n).2.1,(hdims n).2.2.1]
    congr 1
    ring
  -- noise consistency by the squeeze
  have habs (Z : ℕ → Ω → ℝ) (hZ : Small P Z) : Small P (fun n ω ↦ |Z n ω|) := by
    intro ε hε
    simpa only [Real.norm_eq_abs,abs_abs] using hZ ε hε
  have hnoise : Small P (fun n ω ↦ fitt n ω-(t+tau n)) := by
    have hY : Small P (fun n ω ↦ |T n ω/(d n+eD n)-(t+tau n)|+|T n ω/eD n-(t+tau n)|) :=
      small_add P _ _ (habs _ hTde) (habs _ hTe)
    apply small_of_norm_le_ae P _ _ hY
    intro n
    filter_upwards [hid n] with ω hω
    have hb := estimate_bounds (d n) (eD n) (S n ω) (T n ω) (hdpos n) (heDpos n) (hSnn n ω) (hTnn n ω)
    rw [← hω] at hb
    obtain ⟨hlo,hhi,_,_⟩ := hb
    dsimp only at hlo hhi
    have hYe : |(|T n ω/(d n+eD n)-(t+tau n)|+|T n ω/eD n-(t+tau n)|)|=
        |T n ω/(d n+eD n)-(t+tau n)|+|T n ω/eD n-(t+tau n)| :=
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [hYe,abs_le]
    constructor
    · have := neg_abs_le (T n ω/(d n+eD n)-(t+tau n))
      have := abs_nonneg (T n ω/eD n-(t+tau n))
      linarith
    · have := le_abs_self (T n ω/eD n-(t+tau n))
      have := abs_nonneg (T n ω/(d n+eD n)-(t+tau n))
      linarith
  -- the row energy over its degrees
  have hdU n : (dimension (rowBlock (m n) (s n)) : ℝ)=(m n : ℝ)-1 := (hdims n).1
  have hdUlim : Tendsto (fun n ↦ dimension (rowBlock (m n) (s n))) atTop atTop := by
    have h : Tendsto (fun n ↦ (m n : ℝ)-1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.comp hmlim)
    exact (tendsto_natCast_atTop_iff (R := ℝ)).mp (h.congr (fun n ↦ (hdU n).symm))
  have hrel := WeightedGaussianEnergy.relative_energy P _ hdUlim zU (fun n ↦ (hsamp n).1)
  have hdet1 : Converges P (fun n _ ↦ lU n/(3*(s n : ℝ))) u := by
    apply ShrinkingProbabilityBounds.deterministic_small
    have h : Tendsto (fun n ↦ t/(3*(s n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hslim).const_mul_atTop
        (show (0 : ℝ) < 3 by norm_num))
    refine h.congr (fun n ↦ ?_)
    dsimp only [lU]
    have hs0 : (s n : ℝ)≠0 := by linarith [hsR n]
    field_simp
    ring
  have hdet2 : Converges P (fun n _ ↦ ((m n : ℝ)-1)/d n) 1 := by
    apply ShrinkingProbabilityBounds.deterministic_small
    have hm1 : Tendsto (fun n ↦ (m n : ℝ)-1+δ) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ (-1)
        (tendsto_natCast_atTop_atTop.comp hmlim))
    have h : Tendsto (fun n ↦ -δ/((m n : ℝ)-1+δ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hm1
    refine h.congr (fun n ↦ ?_)
    rw [hd n]
    have : (0 : ℝ) < (m n : ℝ)-1+δ := by linarith [hmR n]
    field_simp
    ring
  have hSU : Converges P (fun n ω ↦ S n ω/(3*(s n : ℝ)*d n)) u := by
    have h1 := mul_converges P _ _ u 1 hdet1 hrel
    have h2 := mul_converges P _ _ (u*1) 1 h1 hdet2
    simp only [mul_one] at h2
    convert h2 using 2 with n ω
    dsimp only [S]
    rw [hdU n]
    have : (0 : ℝ) < 3*(s n : ℝ) := by linarith [hsR n]
    have : (0 : ℝ) < (m n : ℝ)-1 := by linarith [hmR n]
    have := hdpos n
    field_simp
  have hTs : Small P (fun n ω ↦ T n ω/(3*(s n : ℝ)*eD n)) := by
    have h1 : Small P (fun n ω ↦ (T n ω/eD n-(t+tau n))*(1/(3*(s n : ℝ)))) := by
      apply small_of_norm_le P _ _ hTe
      intro n ω
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
      have h3 : |1/(3*(s n : ℝ))| ≤ 1 := by
        rw [abs_of_pos (by have := hsR n; positivity),div_le_one (by have := hsR n; positivity)]
        linarith [hsR n]
      have := abs_nonneg (T n ω/eD n-(t+tau n))
      nlinarith
    have h2 : Small P (fun n (_ : Ω) ↦ (t+tau n)/(3*(s n : ℝ))) := by
      apply ShrinkingProbabilityBounds.deterministic_small
      have hb n : |(t+tau n)/(3*(s n : ℝ))| ≤ (t+K)/(3*(s n : ℝ)) := by
        rw [abs_div,abs_of_pos (by have := htau n; positivity),abs_of_pos (by have := hsR n; positivity)]
        exact div_le_div_of_nonneg_right (by linarith [hupper n]) (by have := hsR n; positivity)
      exact squeeze_zero_norm hb (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hslim).const_mul_atTop (show (0 : ℝ) < 3 by norm_num)))
    have h := small_add P _ _ h1 h2
    convert h using 3 with n ω
    have := heDpos n
    have hs0 : (s n : ℝ)≠0 := by linarith [hsR n]
    field_simp
    ring
  -- variance-component limit
  have hvar : Converges P (fun n ω ↦ (fitL n ω-fitt n ω)/(3*(s n : ℝ))) u := by
    have hY : Small P (fun n ω ↦ |S n ω/(3*(s n : ℝ)*d n)-u|+|T n ω/(3*(s n : ℝ)*eD n)|) :=
      small_add P _ _ (habs _ hSU) (habs _ hTs)
    apply small_of_norm_le_ae P _ _ hY
    intro n
    filter_upwards [hid n] with ω hω
    have hb := estimate_bounds (d n) (eD n) (S n ω) (T n ω) (hdpos n) (heDpos n) (hSnn n ω) (hTnn n ω)
    rw [← hω] at hb
    obtain ⟨_,_,_,hcase⟩ := hb
    have hs3 : (0 : ℝ) < 3*(s n : ℝ) := by linarith [hsR n]
    have hYe : |(|S n ω/(3*(s n : ℝ)*d n)-u|+|T n ω/(3*(s n : ℝ)*eD n)|)|=
        |S n ω/(3*(s n : ℝ)*d n)-u|+|T n ω/(3*(s n : ℝ)*eD n)| :=
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [hYe]
    rcases hcase with hc | ⟨hlt,heq⟩
    · have h1 : fitL n ω=S n ω/d n := congrArg Prod.fst hc
      have h2 : fitt n ω=T n ω/eD n := congrArg Prod.snd hc
      have he1 : (fitL n ω-fitt n ω)/(3*(s n : ℝ))-u=
          (S n ω/(3*(s n : ℝ)*d n)-u)-T n ω/(3*(s n : ℝ)*eD n) := by
        rw [h1,h2]
        have := hdpos n; have := heDpos n
        have hs0 : (s n : ℝ)≠0 := by linarith [hsR n]
        field_simp
        ring
      rw [he1]
      exact (abs_sub _ _)
    · dsimp only at heq
      rw [heq,sub_self,zero_div,zero_sub,abs_neg,abs_of_nonneg hu]
      have hle : S n ω/(3*(s n : ℝ)*d n) ≤ T n ω/(3*(s n : ℝ)*eD n) := by
        have e1 : S n ω/(3*(s n : ℝ)*d n)=(S n ω/d n)/(3*(s n : ℝ)) := by
          rw [div_div,mul_comm]
        have e2 : T n ω/(3*(s n : ℝ)*eD n)=(T n ω/eD n)/(3*(s n : ℝ)) := by
          rw [div_div,mul_comm]
        rw [e1,e2]
        exact div_le_div_of_nonneg_right hlt.le hs3.le
      have := neg_abs_le (S n ω/(3*(s n : ℝ)*d n)-u)
      have := le_abs_self (T n ω/(3*(s n : ℝ)*eD n))
      linarith
  refine ⟨hnoise,hvar,?_⟩
  -- interior fit with probability tending to one
  intro hupos
  have hsm1 := hSU (u/4) (by positivity)
  have hsm2 := hTs (u/4) (by positivity)
  have hsum := hsm1.add hsm2
  rw [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hid n] with ω hω hle
  change fitL n ω ≤ fitt n ω at hle
  by_contra hh
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt,Real.norm_eq_abs] at hh
  obtain ⟨hA,hB⟩ := hh
  have hs3 : (0 : ℝ) < 3*(s n : ℝ) := by linarith [hsR n]
  have hgt : T n ω/(3*(s n : ℝ)*eD n) < S n ω/(3*(s n : ℝ)*d n) := by
    have := abs_le.mp hA; have := abs_le.mp hB
    linarith
  have hgt' : T n ω/eD n < S n ω/d n := by
    have e1 : S n ω/(3*(s n : ℝ)*d n)=(S n ω/d n)/(3*(s n : ℝ)) := by rw [div_div,mul_comm]
    have e2 : T n ω/(3*(s n : ℝ)*eD n)=(T n ω/eD n)/(3*(s n : ℝ)) := by rw [div_div,mul_comm]
    rw [e1,e2] at hgt
    exact (div_lt_div_iff_of_pos_right hs3).mp hgt
  have hb := estimate_bounds (d n) (eD n) (S n ω) (T n ω) (hdpos n) (heDpos n) (hSnn n ω) (hTnn n ω)
  have hc := hb.2.2.1 hgt'
  rw [hc] at hω
  have h1 : fitL n ω=S n ω/d n := congrArg Prod.fst hω
  have h2 : fitt n ω=T n ω/eD n := congrArg Prod.snd hω
  rw [h1,h2] at hle
  linarith


/-- Theorem `thm:omitted-crossed-power`, estimator assertions: with m,k → ∞,
every global ML/REML fit satisfies sigma-hat^2-(sigma^2+tau_n^2) → 0 and
u-hat → u, and for u > 0 the fit is interior with probability tending to
one. (The fixed-coefficient formulas are `gls_ols`.) -/
theorem estimator_limits (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m s : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hs : ∀ n, 0 < s n)
    (hmlim : Tendsto m atTop atTop) (hslim : Tendsto s atTop atTop)
    (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 ≤ tau n) (K : ℝ) (hK : 0 ≤ K) (hupper : ∀ n, tau n ≤ K)
    (e : (n : ℕ) → Ω → OObs (m n) (s n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasGaussianLaw (e n) (P n)) (hmean : ∀ n i, (∫ ω, e n ω i ∂P n)=0)
    (hcov : ∀ n, covarianceMatrix (e n) (P n)=ocCovariance (m n) (s n) t u (tau n))
    (β : ℕ → Unit ⊕ Unit → ℝ) (fitt fitL : ℕ → Ω → ℝ)
    (hft : ∀ n ω, 0 < fitt n ω) (hfeasible : ∀ n ω, fitt n ω ≤ fitL n ω)
    (restricted : Bool)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ a b, 0 < b → b ≤ a →
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n))
        (fitt n ω) (fitL n ω) (design (m n) (s n) *ᵥ β n+e n ω) ≤
      BalancedOneLevelConsistency.objective restricted (m n) (3*s n) (slopeColumn (m n) (s n)) b a
        (design (m n) (s n) *ᵥ β n+e n ω)) :
    Small P (fun n ω ↦ fitt n ω-(t+tau n)) ∧
    Converges P (fun n ω ↦ BalancedCrossedLikelihood.variances (rows (m n)) (3*s n) (fitt n ω)
      (fun _ ↦ fitL n ω) ()) u ∧
    (0 < u → Tendsto (fun n ↦ P n {ω | fitL n ω ≤ fitt n ω}) atTop (𝓝 0)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Filter.tendsto_atTop.1 hmlim) 2)
  have h := estimator_limits_tail (fun n ↦ P (n+N)) (fun n ↦ m (n+N)) (fun n ↦ s (n+N))
    (fun n ↦ hN (n+N) (by omega)) (fun n ↦ hs (n+N)) (hmlim.comp (tendsto_add_atTop_nat N))
    (hslim.comp (tendsto_add_atTop_nat N)) t u ht hu (fun n ↦ tau (n+N)) (fun n ↦ htau (n+N)) K hK
    (fun n ↦ hupper (n+N)) (fun n ↦ e (n+N)) (fun n ↦ hme (n+N)) (fun n ↦ he (n+N))
    (fun n ↦ hmean (n+N)) (fun n ↦ hcov (n+N)) (fun n ↦ β (n+N)) (fun n ↦ fitt (n+N))
    (fun n ↦ fitL (n+N)) (fun n ↦ hft (n+N)) (fun n ↦ hfeasible (n+N)) restricted
    (fun n ↦ hfit (n+N))
  have hvar n ω : BalancedCrossedLikelihood.variances (rows (m n)) (3*s n) (fitt n ω)
      (fun _ ↦ fitL n ω) ()=(fitL n ω-fitt n ω)/(3*(s n : ℝ)) := by
    unfold BalancedCrossedLikelihood.variances
    rw [groupSize_rows (m n) (s n) (hm n)]
  refine ⟨(MLPrediction.small_shift_iff P _ N).mp h.1,?_,?_⟩
  · have h2 := (MLPrediction.small_shift_iff P (fun n ω ↦ (fitL n ω-fitt n ω)/(3*(s n : ℝ))-u) N).mp h.2.1
    simpa only [Converges,hvar] using h2
  · intro hupos
    exact (tendsto_add_atTop_iff_nat N).mp (h.2.2 hupos)

end ScalarFOCFit
end ResidualProcesses

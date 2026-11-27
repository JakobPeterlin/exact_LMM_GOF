import ResidualProcesses.ScalarFColumns
import ResidualProcesses.BoundedProcesses
import ResidualProcesses.DataDrivenWeight

/-! Exact scalar representation of the actual fitted F threshold process at
every real threshold, for the primary data and for covariance-generated
Gaussian references, and its supremum-norm path in `BoundedPath ℝ`:
W(q) = Δ(q) Z/√18 with Δ the profile second difference of the weights. -/
open Matrix Finset
open scoped MatrixOrder
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFProcess
open BalancedCrossedCounts RepeatedProfileDesign OmittedSlopeContrast OmittedSlopeFMatrix
open OmittedSlopeFRankLaw BoundedProcesses QuinticSmoothing
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The fitted F process at an arbitrary threshold q, with weight function w
applied to the fitted F ordering minus the threshold. -/
noncomputable def process (m : L → ℕ) (s : ℕ) (t : ℝ) (lam : L → ℝ) (w : ℝ → ℝ)
    (alpha beta : ℝ) (y : Obs m (3*s) → ℝ) (q : ℝ) : ℝ :=
  (Real.sqrt (Fintype.card (Obs m (3*s)) : ℝ))⁻¹*
    ((weights m s (fun x ↦ w (alpha+beta*x-q))).transpose *ᵥ (primary m s t lam *ᵥ y)) ()

/-- Profile second difference of the weights. -/
noncomputable def delta (w : ℝ → ℝ) (alpha beta q : ℝ) : ℝ :=
  w (alpha-beta-q)-2*w (alpha-q)+w (alpha+beta-q)

theorem coefficient_delta (w : ℝ → ℝ) (alpha beta q : ℝ) :
    coefficient (fun x ↦ w (alpha+beta*x-q))=delta w alpha beta q/6 := by
  unfold coefficient delta
  norm_num
  ring_nf

theorem sqrt_identity (N : ℝ) (hN : 0 ≤ N) :
    Real.sqrt (2*N)*Real.sqrt 18=6*Real.sqrt N := by
  rw [← Real.sqrt_mul (by positivity)]
  have h : 2*N*18=6^2*N := by ring
  rw [h,Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]

/-- Primary representation: the fitted F process is the profile second
difference times the normalized contrast Z_n, divided by √18. -/
theorem primary_representation (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) (w : ℝ → ℝ)
    (alpha beta : ℝ) (y : Obs m (3*s) → ℝ) (q : ℝ) :
    process m s t lam w alpha beta y q=delta w alpha beta q*contrast m s t y/Real.sqrt 18 := by
  unfold process contrast
  rw [Matrix.mulVec_mulVec,primary_weight_row m hm s hs l t ht lam hlam,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul,coefficient_delta]
  have hN : (0 : ℝ) ≤ (Fintype.card (Obs m (3*s)) : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < (Fintype.card (Obs m (3*s)) : ℝ) := by
    have : Nonempty (Obs m (3*s)) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,by omega⟩)⟩
    exact_mod_cast Fintype.card_pos
  have hsN := Real.sqrt_pos.mpr hpos
  have hst := Real.sqrt_pos.mpr ht
  have h18 : (0 : ℝ) < Real.sqrt 18 := Real.sqrt_pos.mpr (by norm_num)
  have hid := sqrt_identity (Fintype.card (Obs m (3*s)) : ℝ) hN
  field_simp
  linear_combination (delta w alpha beta q*((quadratic m s).transpose *ᵥ y) ())*hid

/-- Secondary representation: with a covariance-generated Gaussian draw the
fitted covariance cancels and only the raw reference contrast remains. -/
theorem secondary_representation (m : L → ℕ) (hm : ∀ r, 0 < m r) (s : ℕ) (hs : 0 < s) (l : L)
    (t : ℝ) (ht : 0 < t) (lam : L → ℝ) (hlam : ∀ r, t ≤ lam r) (w : ℝ → ℝ)
    (alpha beta : ℝ) (ξ : Obs m (3*s) → ℝ) (q : ℝ) :
    process m s t lam w alpha beta
      (CFC.sqrt (BalancedCrossedLikelihood.covariance m (3*s) t lam) *ᵥ ξ) q=
      delta w alpha beta q*reference m s ξ/Real.sqrt 18 := by
  unfold process reference
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    reference_weight_row m hm s hs l t ht lam hlam,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul,coefficient_delta]
  have hN : (0 : ℝ) ≤ (Fintype.card (Obs m (3*s)) : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < (Fintype.card (Obs m (3*s)) : ℝ) := by
    have : Nonempty (Obs m (3*s)) := ⟨(fun r ↦ ⟨0,hm r⟩,⟨0,by omega⟩)⟩
    exact_mod_cast Fintype.card_pos
  have hsN := Real.sqrt_pos.mpr hpos
  have h18 : (0 : ℝ) < Real.sqrt 18 := Real.sqrt_pos.mpr (by norm_num)
  have hid := sqrt_identity (Fintype.card (Obs m (3*s)) : ℝ) hN
  field_simp
  linear_combination (delta w alpha beta q*((quadratic m s).transpose *ᵥ ξ) ())*hid

/-- At the observed grid thresholds the process is the actual grid process. -/
theorem grid_process (m : L → ℕ) (s : ℕ) (t : ℝ) (lam : L → ℝ)
    (useIndicator : Bool) (scale alpha beta : ℝ) (y : Obs m (3*s) → ℝ)
    (i : Fin (Fintype.card (Obs m (3*s)))) :
    OmittedSlopeFRanks.gridProcess m s t lam useIndicator scale alpha beta y i=
      process m s t lam (OmittedSlopeFWeights.weight useIndicator scale) alpha beta y
        (ScalarFColumns.ordering m s alpha beta i) := rfl

/-! ### Supremum-norm paths -/

theorem sigma_bounds (lam x : ℝ) : 0 ≤ sigma lam x ∧ sigma lam x ≤ 1 := base_bounds (lam*x)

theorem delta_bound (lam alpha beta q : ℝ) : |delta (sigma lam) alpha beta q| ≤ 4 := by
  unfold delta
  have h1 := sigma_bounds lam (alpha-beta-q)
  have h2 := sigma_bounds lam (alpha-q)
  have h3 := sigma_bounds lam (alpha+beta-q)
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

/-- The quintic second difference as a bounded path. -/
noncomputable def deltaPath (θ : ℝ × ℝ × ℝ) : BoundedPath ℝ :=
  ⟨fun q ↦ delta (sigma θ.2.2) θ.1 θ.2.1 q,memℓp_infty ⟨4,by
    rintro _ ⟨q,rfl⟩
    simpa only [Real.norm_eq_abs] using delta_bound θ.2.2 θ.1 θ.2.1 q⟩⟩

@[simp] theorem deltaPath_apply (θ : ℝ × ℝ × ℝ) (q : ℝ) :
    deltaPath θ q=delta (sigma θ.2.2) θ.1 θ.2.1 q := rfl

/-- The process path z Δ/√18 for a parameter (alpha, beta, lambda). -/
noncomputable def path (p : ℝ × (ℝ × ℝ × ℝ)) : BoundedPath ℝ :=
  (p.1/Real.sqrt 18) • deltaPath p.2

theorem path_apply (p : ℝ × (ℝ × ℝ × ℝ)) (q : ℝ) :
    path p q=delta (sigma p.2.2.2) p.2.1 p.2.2.1 q*p.1/Real.sqrt 18 := by
  change (p.1/Real.sqrt 18)*deltaPath p.2 q=_
  rw [deltaPath_apply]
  ring

/-- Scale-uniform and shift-Lipschitz control of one quintic weight. -/
theorem sigma_param_bound (lam lam' x x' : ℝ) (hl : 0 < lam) (hl' : 0 < lam') :
    |sigma lam x-sigma lam' x'| ≤ 15/8*lam*|x-x'|+15/8*|lam'-lam|/min lam lam' := by
  have h1 : |sigma lam x-sigma lam x'| ≤ 15/8*lam*|x-x'| := by
    have h := DataDrivenWeight.abs_base_sub_le (lam*x) (lam*x')
    have he : lam*x-lam*x'=lam*(x-x') := by ring
    rw [he,abs_mul,abs_of_pos hl] at h
    simpa only [sigma,mul_assoc] using h
  have h2 : |sigma lam x'-sigma lam' x'| ≤ 15/8*|lam'-lam|/min lam lam' := by
    rw [abs_sub_comm]
    exact DataDrivenWeight.abs_sigma_scale_sub_le lam lam' x' hl hl'
  calc
    _ = |(sigma lam x-sigma lam x')+(sigma lam x'-sigma lam' x')| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Explicit modulus of the second-difference path in its parameters. -/
theorem deltaPath_dist (θ θ' : ℝ × ℝ × ℝ) (hl : 0 < θ.2.2) (hl' : 0 < θ'.2.2) :
    dist (deltaPath θ) (deltaPath θ') ≤
      4*(15/8*θ.2.2*(|θ.1-θ'.1|+|θ.2.1-θ'.2.1|)+15/8*|θ'.2.2-θ.2.2|/min θ.2.2 θ'.2.2) := by
  have hb : 0 ≤ 15/8*θ.2.2*(|θ.1-θ'.1|+|θ.2.1-θ'.2.1|)+15/8*|θ'.2.2-θ.2.2|/min θ.2.2 θ'.2.2 := by
    have := lt_min hl hl'
    positivity
  apply (path_dist_le_iff _ _ (by positivity)).mpr
  intro q
  simp only [deltaPath_apply,delta]
  have e1 := sigma_param_bound θ.2.2 θ'.2.2 (θ.1-θ.2.1-q) (θ'.1-θ'.2.1-q) hl hl'
  have e2 := sigma_param_bound θ.2.2 θ'.2.2 (θ.1-q) (θ'.1-q) hl hl'
  have e3 := sigma_param_bound θ.2.2 θ'.2.2 (θ.1+θ.2.1-q) (θ'.1+θ'.2.1-q) hl hl'
  have d1 : |θ.1-θ.2.1-q-(θ'.1-θ'.2.1-q)| ≤ |θ.1-θ'.1|+|θ.2.1-θ'.2.1| := by
    have := abs_sub (θ.1-θ'.1) (θ.2.1-θ'.2.1)
    calc _ = |(θ.1-θ'.1)-(θ.2.1-θ'.2.1)| := by ring_nf
      _ ≤ _ := this
  have d2 : |θ.1-q-(θ'.1-q)| ≤ |θ.1-θ'.1|+|θ.2.1-θ'.2.1| := by
    have : |θ.1-q-(θ'.1-q)|=|θ.1-θ'.1| := by ring_nf
    rw [this]
    linarith [abs_nonneg (θ.2.1-θ'.2.1)]
  have d3 : |θ.1+θ.2.1-q-(θ'.1+θ'.2.1-q)| ≤ |θ.1-θ'.1|+|θ.2.1-θ'.2.1| := by
    calc _ = |(θ.1-θ'.1)+(θ.2.1-θ'.2.1)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hlp : 0 ≤ 15/8*θ.2.2 := by positivity
  have f1 := mul_le_mul_of_nonneg_left d1 hlp
  have f2 := mul_le_mul_of_nonneg_left d2 hlp
  have f3 := mul_le_mul_of_nonneg_left d3 hlp
  have habs : |sigma θ.2.2 (θ.1-θ.2.1-q)-2*sigma θ.2.2 (θ.1-q)+sigma θ.2.2 (θ.1+θ.2.1-q)-
      (sigma θ'.2.2 (θ'.1-θ'.2.1-q)-2*sigma θ'.2.2 (θ'.1-q)+sigma θ'.2.2 (θ'.1+θ'.2.1-q))| ≤
      |sigma θ.2.2 (θ.1-θ.2.1-q)-sigma θ'.2.2 (θ'.1-θ'.2.1-q)|+
        2*|sigma θ.2.2 (θ.1-q)-sigma θ'.2.2 (θ'.1-q)|+
        |sigma θ.2.2 (θ.1+θ.2.1-q)-sigma θ'.2.2 (θ'.1+θ'.2.1-q)| := by
    have := abs_add_le (sigma θ.2.2 (θ.1-θ.2.1-q)-sigma θ'.2.2 (θ'.1-θ'.2.1-q))
      (-2*(sigma θ.2.2 (θ.1-q)-sigma θ'.2.2 (θ'.1-q)))
    have h2 := abs_add_le ((sigma θ.2.2 (θ.1-θ.2.1-q)-sigma θ'.2.2 (θ'.1-θ'.2.1-q))+
      (-2*(sigma θ.2.2 (θ.1-q)-sigma θ'.2.2 (θ'.1-q))))
      (sigma θ.2.2 (θ.1+θ.2.1-q)-sigma θ'.2.2 (θ'.1+θ'.2.1-q))
    have h3 : |-2*(sigma θ.2.2 (θ.1-q)-sigma θ'.2.2 (θ'.1-q))|=
        2*|sigma θ.2.2 (θ.1-q)-sigma θ'.2.2 (θ'.1-q)| := by
      rw [abs_mul]; norm_num
    calc _ = |(sigma θ.2.2 (θ.1-θ.2.1-q)-sigma θ'.2.2 (θ'.1-θ'.2.1-q))+
          (-2*(sigma θ.2.2 (θ.1-q)-sigma θ'.2.2 (θ'.1-q)))+
          (sigma θ.2.2 (θ.1+θ.2.1-q)-sigma θ'.2.2 (θ'.1+θ'.2.1-q))| := by ring_nf
      _ ≤ _ := by linarith
  linarith

/-- The second-difference path is continuous where the scale is positive. -/
theorem deltaPath_continuousOn : ContinuousOn deltaPath {θ : ℝ × ℝ × ℝ | 0 < θ.2.2} := by
  intro θ hθ
  have hθ' : 0 < θ.2.2 := hθ
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- bound function vanishing at θ
  let F : ℝ × ℝ × ℝ → ℝ := fun θ' ↦
    4*(15/8*θ.2.2*(|θ.1-θ'.1|+|θ.2.1-θ'.2.1|)+15/8*|θ'.2.2-θ.2.2|/min θ.2.2 θ'.2.2)
  have hF : ContinuousAt F θ := by
    have hmin : ContinuousAt (fun θ' : ℝ × ℝ × ℝ ↦ min θ.2.2 θ'.2.2) θ := by fun_prop
    have hne : min θ.2.2 θ.2.2 ≠ 0 := by rw [min_self]; exact hθ'.ne'
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.add
    · fun_prop
    · exact ContinuousAt.div (by fun_prop) hmin hne
  have hF0 : F θ=0 := by simp [F]
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hF ε hε
  refine ⟨min δ θ.2.2,lt_min hδ hθ',fun {θ'} hθ'd ↦ ?_⟩
  have hdθ : dist θ' θ < δ := hθ'd.trans_le (min_le_left _ _)
  have hl' : 0 < θ'.2.2 := by
    have h1 : dist θ'.2.2 θ.2.2 ≤ dist θ' θ := by
      rw [Prod.dist_eq,Prod.dist_eq]
      exact (le_max_right _ _).trans (le_max_right _ _)
    rw [Real.dist_eq] at h1
    have h2 := hθ'd.trans_le (min_le_right _ _)
    have := abs_lt.mp (lt_of_le_of_lt h1 h2)
    linarith [this.1]
  have hb := deltaPath_dist θ θ' hθ' hl'
  have hFd := hd hdθ
  rw [hF0,Real.dist_eq,sub_zero] at hFd
  rw [dist_comm]
  exact hb.trans_lt ((le_abs_self _).trans_lt hFd)

/-- The process path is continuous where the scale is positive. -/
theorem path_continuousOn :
    ContinuousOn path (Set.univ ×ˢ {θ : ℝ × ℝ × ℝ | 0 < θ.2.2}) := by
  have h1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ p.1/Real.sqrt 18)
      (Set.univ ×ˢ {θ : ℝ × ℝ × ℝ | 0 < θ.2.2}) := by fun_prop
  have h2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ deltaPath p.2)
      (Set.univ ×ˢ {θ : ℝ × ℝ × ℝ | 0 < θ.2.2}) :=
    deltaPath_continuousOn.comp continuous_snd.continuousOn (fun p hp ↦ hp.2)
  exact h1.smul h2

/-- A globally measurable version that agrees with the path at positive scale. -/
noncomputable def pathMap (p : ℝ × (ℝ × ℝ × ℝ)) : BoundedPath ℝ := by
  classical
  exact (Set.univ ×ˢ {θ : ℝ × ℝ × ℝ | 0 < θ.2.2}).piecewise path 0 p

theorem pathMap_eq (p : ℝ × (ℝ × ℝ × ℝ)) (hp : 0 < p.2.2.2) : pathMap p=path p := by
  classical
  unfold pathMap
  rw [Set.piecewise_eq_of_mem]
  exact ⟨Set.mem_univ _,hp⟩

theorem pathMap_measurable [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)] :
    Measurable pathMap := by
  classical
  have hs : MeasurableSet ((Set.univ : Set ℝ) ×ˢ {θ : ℝ × ℝ × ℝ | 0 < θ.2.2}) :=
    MeasurableSet.univ.prod (measurableSet_lt measurable_const (by fun_prop))
  have h := ContinuousOn.measurable_piecewise (α := ℝ × (ℝ × ℝ × ℝ)) (f := path)
    (g := fun _ ↦ (0 : BoundedPath ℝ)) path_continuousOn continuousOn_const hs
  unfold pathMap
  convert h using 1

theorem pathMap_continuousOn :
    ContinuousOn pathMap (Set.univ ×ˢ {θ : ℝ × ℝ × ℝ | 0 < θ.2.2}) := by
  apply path_continuousOn.congr
  intro p hp
  exact pathMap_eq p hp.2

end ScalarFProcess
end ResidualProcesses

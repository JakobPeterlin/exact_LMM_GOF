import ResidualProcesses.BoundaryLikelihood

/-! Uniqueness of the actual unequal-degrees constrained variance minimizer.
This connects statements about every global fit to the displayed pooled
estimator; no optimizer formula is postulated as a fitting assumption. -/

set_option autoImplicit false
namespace ResidualProcesses
namespace BoundaryLikelihoodUniqueness
open BoundaryLikelihood

noncomputable def slack (x : ℝ) := x-1-Real.log x

theorem slack_nonnegative (x : ℝ) (hx : 0 < x) : 0 ≤ slack x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

theorem slack_zero (x : ℝ) (hx : 0 < x) (hz : slack x=0) : x=1 := by
  by_contra hh
  have ht := Real.log_lt_sub_one_of_pos hx hh
  dsimp [slack] at hz
  linarith

/-- The exact likelihood gap is a nonnegative log slack plus a linear
precision residual. The latter cancels between the two pooled coordinates. -/
theorem loss_gap (d S p v : ℝ) (hp : 0 < p) (hv : 0 < v) :
    loss d S v-loss d S p=d*slack (p/v)+(S-d*p)*(1/v-1/p) := by
  rw [slack,Real.log_div hp.ne' hv.ne']
  dsimp [loss]
  field_simp
  ring

/-- The scalar variance likelihood has exactly one positive minimizer. -/
theorem scalar_unique (d S v : ℝ) (hd : 0 < d) (hS : 0 < S) (hv : 0 < v)
    (hmin : loss d S v ≤ loss d S (S/d)) : v=S/d := by
  have hp : 0 < S/d := div_pos hS hd
  have hg := loss_gap d S (S/d) v hp hv
  have hn := slack_nonnegative (S/d/v) (div_pos hp hv)
  have hc : S-d*(S/d)=0 := by field_simp; ring
  rw [hc,zero_mul,add_zero] at hg
  have hs : slack (S/d/v)=0 := by nlinarith
  have he := slack_zero (S/d/v) (div_pos hp hv) hs
  exact ((div_eq_one_iff_eq hv.ne').mp he).symm

/-- At a pooled optimum both positive log slacks must vanish; this covers
the equality of the two unconstrained variance estimates as well. -/
theorem pooled_unique (d e S T v w : ℝ) (hd : 0 < d) (he : 0 < e)
    (hS : 0 < S) (hT : 0 < T) (horder : S/d ≤ T/e)
    (hw : 0 < w) (hwv : w ≤ v)
    (hmin : loss d S v+loss e T w ≤
      loss d S ((S+T)/(d+e))+loss e T ((S+T)/(d+e))) :
    v=(S+T)/(d+e) ∧ w=(S+T)/(d+e) := by
  let p := (S+T)/(d+e)
  have hp : 0 < p := div_pos (add_pos hS hT) (add_pos hd he)
  have hv : 0 < v := hw.trans_le hwv
  have hsum : (d+e)*p=S+T := by dsimp [p]; field_simp
  have hsign : 0 ≤ T-e*p := by
    have hh := (div_le_div_iff₀ hd he).mp horder
    have hrel : (d+e)*(T-e*p)=d*T-e*S := by nlinarith [hsum]
    nlinarith
  have hres := mul_nonneg hsign (sub_nonneg.mpr (one_div_le_one_div_of_le hw hwv))
  have hbalance : (S-d*p)*(1/v-1/p)+(T-e*p)*(1/w-1/p)=
      (T-e*p)*(1/w-1/v) := by
    have hh : S-d*p= -(T-e*p) := by linarith
    rw [hh]
    ring
  have hgap₁ := loss_gap d S p v hp hv
  have hgap₂ := loss_gap e T p w hp hw
  have hn₁ := slack_nonnegative (p/v) (div_pos hp hv)
  have hn₂ := slack_nonnegative (p/w) (div_pos hp hw)
  have hmin' : loss d S v+loss e T w ≤ loss d S p+loss e T p := hmin
  have hz₁ : slack (p/v)=0 := by nlinarith
  have hz₂ : slack (p/w)=0 := by nlinarith
  exact ⟨((div_eq_one_iff_eq hv.ne').mp (slack_zero _ (div_pos hp hv) hz₁)).symm,
    ((div_eq_one_iff_eq hw.ne').mp (slack_zero _ (div_pos hp hw) hz₂)).symm⟩

/-- Every feasible global fit is the explicit unequal-degrees pooled or
unpooled estimator. Both sums of squares must be positive. -/
theorem estimate_unique (d e S T v w : ℝ) (hd : 0 < d) (he : 0 < e)
    (hS : 0 < S) (hT : 0 < T) (hw : 0 < w) (hwv : w ≤ v)
    (hfit : ∀ a b, 0 < b → b ≤ a → loss d S v+loss e T w ≤ loss d S a+loss e T b) :
    (v,w)=estimate d e S T := by
  have hp := estimate_global d e S T hd he hS hT
  have hh := hfit _ _ hp.1 hp.2.1
  by_cases hc : S/d < T/e
  · simp only [estimate,if_pos hc] at hh ⊢
    obtain ⟨h₁,h₂⟩ := pooled_unique d e S T v w hd he hS hT hc.le hw hwv hh
    exact Prod.ext h₁ h₂
  · simp only [estimate,if_neg hc] at hh ⊢
    have h₁ := Likelihood.scaleLoss_minimized d (S/d) v hd.le (div_pos hS hd) (hw.trans_le hwv)
    have h₂ := Likelihood.scaleLoss_minimized e (T/e) w he.le (div_pos hT he) hw
    have heq (a b z : ℝ) (ha : a ≠ 0) : Likelihood.scaleLoss a (b/a) z=loss a b z := by
      dsimp [Likelihood.scaleLoss,loss]
      rw [mul_div_cancel₀ _ ha]
    rw [heq _ _ _ hd.ne',heq _ _ _ hd.ne'] at h₁
    rw [heq _ _ _ he.ne',heq _ _ _ he.ne'] at h₂
    exact Prod.ext (scalar_unique d S v hd hS (hw.trans_le hwv) (by linarith))
      (scalar_unique e T w he hT hw (by linarith))

end BoundaryLikelihoodUniqueness
end ResidualProcesses

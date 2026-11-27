import ResidualProcesses.Likelihood
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Scalar likelihood calculations used at variance-component boundaries.
The unequal-degrees pooled estimator and coordinate score bounds follow from
actual objective inequalities. These finite calculations are not by themselves
a verification of the balanced-design sampling/calibration theorem. -/

open Filter Topology

set_option autoImplicit false

namespace ResidualProcesses
namespace BoundaryLikelihood

noncomputable def loss (d S z : ℝ) := d*Real.log z+S/z

/-- Unequal residual degrees are retained in both loss terms. -/
theorem pooled_minimum (d e S T v w : ℝ) (hd : 0 < d) (he : 0 < e)
    (hS : 0 < S) (hT : 0 < T) (horder : S/d ≤ T/e)
    (hw : 0 < w) (hwv : w ≤ v) :
    let p := (S+T)/(d+e)
    loss d S p+loss e T p ≤ loss d S v+loss e T w := by
  intro p
  have hp : 0 < p := div_pos (add_pos hS hT) (add_pos hd he)
  have hv : 0 < v := hw.trans_le hwv
  have hsum : (d+e)*p=S+T := by dsimp [p]; field_simp
  have hsign : 0 ≤ T-e*p := by
    have hh := (div_le_div_iff₀ hd he).mp horder
    have hrel : (d+e)*(T-e*p)=d*T-e*S := by nlinarith [hsum]
    nlinarith
  have hr : 0 ≤ 1/w-1/v := sub_nonneg.mpr (one_div_le_one_div_of_le hw hwv)
  have hm := mul_nonneg hsign hr
  have hlv := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hp hv)) hd.le
  have hlw := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hp hw)) he.le
  rw [Real.log_div hp.ne' hv.ne'] at hlv
  rw [Real.log_div hp.ne' hw.ne'] at hlw
  have hquot : S/p+T/p=d+e := by rw [← add_div,← hsum]; field_simp
  have hbalance : (S-d*p)/v+(T-e*p)/w=(T-e*p)*(1/w-1/v) := by
    have hh : S-d*p= -(T-e*p) := by linarith
    rw [hh]; ring
  dsimp [loss]
  have hb : 0 ≤ (S-d*p)/v+(T-e*p)/w := hbalance ▸ hm
  simp only [sub_div,div_eq_mul_inv] at hlv hlw hb hquot ⊢
  nlinarith

/-- The unpooled minimum keeps the two different denominator degrees. -/
theorem unpooled_minimum (d e S T v w : ℝ) (hd : 0 < d) (he : 0 < e)
    (hS : 0 < S) (hT : 0 < T) (hv : 0 < v) (hw : 0 < w) :
    loss d S (S/d)+loss e T (T/e) ≤ loss d S v+loss e T w := by
  have hs := Likelihood.scaleLoss_minimized d (S/d) v hd.le (div_pos hS hd) hv
  have ht := Likelihood.scaleLoss_minimized e (T/e) w he.le (div_pos hT he) hw
  have heq (a b z : ℝ) (ha : a ≠ 0) : Likelihood.scaleLoss a (b/a) z=loss a b z := by
    dsimp [Likelihood.scaleLoss,loss]
    rw [mul_div_cancel₀ _ ha]
  rw [heq _ _ _ hd.ne',heq _ _ _ hd.ne'] at hs
  rw [heq _ _ _ he.ne',heq _ _ _ he.ne'] at ht
  exact add_le_add hs ht

noncomputable def estimate (d e S T : ℝ) : ℝ × ℝ :=
  if S/d < T/e then ((S+T)/(d+e),(S+T)/(d+e)) else (S/d,T/e)

/-- The displayed pooled/unpooled estimator is feasible and globally optimal
for the one-level ML or REML scalar objective, including a zero fitted component. -/
theorem estimate_global (d e S T : ℝ) (hd : 0 < d) (he : 0 < e)
    (hS : 0 < S) (hT : 0 < T) :
    0 < (estimate d e S T).2 ∧ (estimate d e S T).2 ≤ (estimate d e S T).1 ∧
    ∀ v w, 0 < w → w ≤ v →
      loss d S (estimate d e S T).1+loss e T (estimate d e S T).2 ≤
      loss d S v+loss e T w := by
  by_cases hh : S/d < T/e
  · simp only [estimate,if_pos hh]
    refine ⟨div_pos (add_pos hS hT) (add_pos hd he),le_rfl,?_⟩
    intro v w hw hwv
    exact pooled_minimum d e S T v w hd he hS hT hh.le hw hwv
  · simp only [estimate,if_neg hh]
    refine ⟨div_pos hT he,le_of_not_gt hh,?_⟩
    intro v w hw hwv
    exact unpooled_minimum d e S T v w hd he hS hT (hw.trans_le hwv) hw

/-- Exact derivative for a coordinate eigenvalue with the ML constant-space
log determinant retained. The REML coordinate omits this extra logarithm. -/
theorem coordinate_derivative (d S c x : ℝ) (hx : 0 < x) (hc : 0 < x+c) :
    HasDerivAt (fun z ↦ loss d S z+Real.log (z+c))
      (d/x-S/x^2+1/(x+c)) x := by
  have h1 := (Real.hasDerivAt_log hx.ne').const_mul d
  have h2 := (hasDerivAt_const x S).div (hasDerivAt_id x) hx.ne'
  have h3 := ((hasDerivAt_id x).add_const c).log hc.ne'
  convert (h1.add h2).add h3 using 1
  · ext z; simp [loss]
  · simp; ring

/-- An interior global coordinate minimum satisfies the actual ML score
identity; this does not assume a score equation as a fitting premise. -/
theorem coordinate_score (d S c t x : ℝ) (ht : 0 < t) (hx : t < x) (hc : 0 ≤ c)
    (hmin : ∀ z, t ≤ z → loss d S x+Real.log (x+c) ≤ loss d S z+Real.log (z+c)) :
    S=d*x+x^2/(x+c) := by
  have hpos : 0 < x := ht.trans hx
  have hpc : 0 < x+c := by positivity
  have hlocal : IsLocalMin (fun z ↦ loss d S z+Real.log (z+c)) x := by
    filter_upwards [eventually_gt_nhds hx] with z hz
    exact hmin z hz.le
  have hzero := hlocal.hasDerivAt_eq_zero (coordinate_derivative d S c x hpos hpc)
  field_simp at hzero
  field_simp
  nlinarith

/-- The retained constant-space term contributes at most one degree of
freedom. Thus the likelihood-derived interior eigenvalue has these bounds. -/
theorem coordinate_bounds (d S c t x : ℝ) (hd : 0 < d) (ht : 0 < t)
    (hx : t < x) (hc : 0 ≤ c)
    (hmin : ∀ z, t ≤ z → loss d S x+Real.log (x+c) ≤ loss d S z+Real.log (z+c)) :
    S/(d+1) ≤ x ∧ x ≤ S/d := by
  have hpos : 0 < x := ht.trans hx
  have hscore := coordinate_score d S c t x ht hx hc hmin
  have hpc : 0 < x+c := by positivity
  have hq : 0 ≤ x^2/(x+c) := div_nonneg (sq_nonneg x) hpc.le
  have hq' : x^2/(x+c) ≤ x := (div_le_iff₀ hpc).mpr (by nlinarith)
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < d+1)).mpr
    nlinarith
  · apply (le_div_iff₀ hd).mpr
    nlinarith

/-- At the constrained endpoint, global optimality supplies the one-sided
score inequality, including a zero fitted variance component. -/
theorem coordinate_boundary (d S c t : ℝ) (ht : 0 < t) (hc : 0 ≤ c)
    (hmin : ∀ z, t ≤ z → loss d S t+Real.log (t+c) ≤ loss d S z+Real.log (z+c)) :
    S ≤ (d+1)*t := by
  have hpc : 0 < t+c := by positivity
  have hlocal : IsLocalMinOn (fun z ↦ loss d S z+Real.log (z+c)) (Set.Ici t) t :=
    (show IsMinOn (fun z ↦ loss d S z+Real.log (z+c)) (Set.Ici t) t from hmin).isLocalMinOn
  have htan : (1 : ℝ) ∈ posTangentConeAt (Set.Ici t) t := by
    rw [one_mem_posTangentConeAt_iff_mem_closure]
    simp only [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self,closure_Ioi,Set.mem_Ici,le_refl]
  have hd := coordinate_derivative d S c t ht hpc
  have hscore := hlocal.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt htan
  have hnonneg : 0 ≤ d/t-S/t^2+1/(t+c) := by simpa using hscore
  have hmul := mul_nonneg hnonneg (sq_nonneg t)
  have hbound : t^2/(t+c) ≤ t := (div_le_iff₀ hpc).mpr (by nlinarith)
  have heq : (d/t-S/t^2+1/(t+c))*t^2=d*t-S+t^2/(t+c) := by field_simp <;> ring
  rw [heq] at hmul
  nlinarith

/-- Both interior and boundary solutions lie in the same clipped interval.
This avoids an unjustified exclusion of finite-sample boundary fits. -/
theorem coordinate_clipped_bounds (d S c t x : ℝ) (hd : 0 < d) (ht : 0 < t)
    (hx : t ≤ x) (hc : 0 ≤ c)
    (hmin : ∀ z, t ≤ z → loss d S x+Real.log (x+c) ≤ loss d S z+Real.log (z+c)) :
    max t (S/(d+1)) ≤ x ∧ x ≤ max t (S/d) := by
  rcases eq_or_lt_of_le hx with he | hi
  · subst x
    have hb := coordinate_boundary d S c t ht hc hmin
    exact ⟨max_le le_rfl ((div_le_iff₀ (by positivity : 0 < d+1)).mpr (by nlinarith)),le_max_left _ _⟩
  · obtain ⟨hl,hu⟩ := coordinate_bounds d S c t x hd ht hi hc hmin
    exact ⟨max_le hx hl,hu.trans (le_max_right _ _)⟩

/-- Derivative of the actual REML eigenvalue loss. -/
theorem loss_derivative (d S x : ℝ) (hx : 0 < x) :
    HasDerivAt (loss d S) (d/x-S/x^2) x := by
  have h1 := (Real.hasDerivAt_log hx.ne').const_mul d
  have h2 := (hasDerivAt_const x S).div (hasDerivAt_id x) hx.ne'
  convert h1.add h2 using 1
  · ext z; simp [loss]
  · simp; ring

/-- A REML coordinate global minimum equals the exact clipped sum-of-squares
estimate, including a zero fitted component. -/
theorem reml_coordinate (d S t x : ℝ) (hd : 0 < d) (ht : 0 < t) (hx : t ≤ x)
    (hmin : ∀ z, t ≤ z → loss d S x ≤ loss d S z) : x=max t (S/d) := by
  rcases eq_or_lt_of_le hx with he | hi
  · subst x
    have hlocal : IsLocalMinOn (loss d S) (Set.Ici t) t :=
      (show IsMinOn (loss d S) (Set.Ici t) t from hmin).isLocalMinOn
    have htan : (1 : ℝ) ∈ posTangentConeAt (Set.Ici t) t := by
      rw [one_mem_posTangentConeAt_iff_mem_closure]
      simp only [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self,closure_Ioi,Set.mem_Ici,le_refl]
    have hscore := hlocal.hasFDerivWithinAt_nonneg
      (loss_derivative d S t ht).hasFDerivAt.hasFDerivWithinAt htan
    have hnonneg : 0 ≤ d/t-S/t^2 := by simpa using hscore
    have hmul := mul_nonneg hnonneg (sq_nonneg t)
    have heq : (d/t-S/t^2)*t^2=d*t-S := by field_simp
    rw [heq] at hmul
    exact (max_eq_left ((div_le_iff₀ hd).mpr (by nlinarith))).symm
  · have hp : 0 < x := ht.trans hi
    have hlocal : IsLocalMin (loss d S) x := by
      filter_upwards [eventually_gt_nhds hi] with z hz
      exact hmin z hz.le
    have hzero := hlocal.hasDerivAt_eq_zero (loss_derivative d S x hp)
    have heq : S=d*x := by field_simp at hzero; nlinarith
    have he : S/d=x := by rw [heq]; field_simp
    rw [he,max_eq_right hx]

/-- A deterministic relative-error bound works uniformly over zero and
positive true components, even when their eigenvalues diverge. -/
theorem clipped_relative_error (d t t₀ a L₀ x : ℝ)
    (hd : 0 < d) (ht : 0 < t) (ht₀ : 0 < t₀) (hL : t₀ ≤ L₀)
    (hlower : d*a/(d+1) ≤ x) (hupper : x ≤ max t a) :
    |x/L₀-1| ≤ |t/t₀-1|+|a/L₀-1|+1/(d+1) := by
  have hL₀ : 0 < L₀ := ht₀.trans_le hL
  have hd1 : 0 < d+1 := by positivity
  have he : 0 ≤ |t/t₀-1| := abs_nonneg _
  have hf : 0 ≤ |a/L₀-1| := abs_nonneg _
  have hrem : 0 < 1/(d+1) := by positivity
  have hat := le_abs_self (t/t₀-1)
  have haa := le_abs_self (a/L₀-1)
  have hal := neg_abs_le (a/L₀-1)
  have htbound : t/L₀ ≤ t/t₀ := div_le_div_of_nonneg_left ht.le ht₀ hL
  have hxb : x/L₀ ≤ 1+|t/t₀-1|+|a/L₀-1| := by
    apply (div_le_iff₀ hL₀).mpr
    apply hupper.trans
    apply max_le
    · apply (div_le_iff₀ hL₀).mp
      linarith
    · apply (div_le_iff₀ hL₀).mp
      linarith
  have hratio : 0 ≤ d/(d+1) := div_nonneg hd.le hd1.le
  have hratio1 : d/(d+1) ≤ 1 := (div_le_one hd1).mpr (by linarith)
  have hprod := mul_le_mul_of_nonneg_left hal hratio
  have hprod' := mul_le_mul_of_nonneg_right hratio1 hf
  have hxl : d/(d+1)*(a/L₀) ≤ x/L₀ := by
    have hh := div_le_div_of_nonneg_right hlower hL₀.le
    convert hh using 1 <;> ring
  have hid : d/(d+1)+1/(d+1)=1 := by field_simp
  apply abs_le.mpr
  constructor <;> nlinarith

/-- The pooled variance lies between the two unpooled values even when the
ML/REML denominator degrees differ. -/
theorem pool_between (d e S T : ℝ) (hd : 0 < d) (he : 0 < e)
    (horder : S/d ≤ T/e) :
    S/d ≤ (S+T)/(d+e) ∧ (S+T)/(d+e) ≤ T/e := by
  have hh := (div_le_div_iff₀ hd he).mp horder
  constructor
  · apply (div_le_div_iff₀ hd (add_pos hd he)).mpr
    nlinarith
  · apply (div_le_div_iff₀ (add_pos hd he) he).mpr
    nlinarith

/-- Both coordinates of the constrained one-level estimator inherit a common
relative-error bound. No separation of positive and zero components or
vanishing probability of pooling is needed. -/
theorem estimate_relative_error (d e S T L₀ t₀ : ℝ)
    (hd : 0 < d) (he : 0 < e) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (ht₀ : 0 < t₀) (hL : t₀ ≤ L₀) :
    |(estimate d e S T).1/L₀-1| ≤ max |(S/d)/L₀-1| |(T/e)/t₀-1| ∧
    |(estimate d e S T).2/t₀-1| ≤ max |(S/d)/L₀-1| |(T/e)/t₀-1| := by
  have hL₀ : 0 < L₀ := ht₀.trans_le hL
  by_cases hh : S/d < T/e
  · simp only [estimate,if_pos hh]
    obtain ⟨hpmin,hpmax⟩ := pool_between d e S T hd he hh.le
    have hsl := neg_abs_le ((S/d)/L₀-1)
    have htu := le_abs_self ((T/e)/t₀-1)
    have hs := le_max_left |(S/d)/L₀-1| |(T/e)/t₀-1|
    have ht := le_max_right |(S/d)/L₀-1| |(T/e)/t₀-1|
    have hLlower := div_le_div_of_nonneg_right hpmin hL₀.le
    have hLupper := (div_le_div_of_nonneg_right hpmax hL₀.le).trans
      (div_le_div_of_nonneg_left (div_nonneg hT he.le) ht₀ hL)
    have htlower := (div_le_div_of_nonneg_left (div_nonneg hS hd.le) ht₀ hL).trans
      (div_le_div_of_nonneg_right hpmin ht₀.le)
    have htupper := div_le_div_of_nonneg_right hpmax ht₀.le
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  · simp only [estimate,if_neg hh]
    exact ⟨le_max_left _ _,le_max_right _ _⟩

end BoundaryLikelihood
end ResidualProcesses

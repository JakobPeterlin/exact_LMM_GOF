import ResidualProcesses.OmittedSlopeGeometry
import ResidualProcesses.InvariantGLS

/-! Explicit original intercept/slope coefficient averages for the repeated
profile design. Their identification with actual OLS is a matrix theorem. -/
open Matrix Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace RepeatedProfileOLS
open BalancedCrossedCounts RepeatedProfileDesign ProjectorFixedSplit
variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def profileEnergy (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) : ℝ :=
  (Fintype.card (BalancedDesign.Cells m) : ℝ)*(∑ j, (x j)^2)
noncomputable def averages (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) :
    Matrix (Unit ⊕ Unit) (Obs m rep) ℝ := fun f i ↦
  Sum.elim (fun _ ↦ 1/(Fintype.card (Obs m rep) : ℝ)) (fun _ ↦ x i.2/profileEnergy m rep x) f

theorem column_sum (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) :
    (∑ i : Obs m rep, x i.2)=(Fintype.card (BalancedDesign.Cells m) : ℝ)*∑ j, x j := by
  rw [Fintype.sum_prod_type]
  simp

theorem column_energy (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) :
    (∑ i : Obs m rep, (x i.2)^2)=profileEnergy m rep x := by
  rw [Fintype.sum_prod_type]
  simp [profileEnergy]

/-- The explicit averages recover both original coefficients exactly. -/
theorem averages_left_inverse (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) :
    averages m rep x*BalancedFixedSpace.design (within m rep x)=1 := by
  letI : Nonempty (BalancedDesign.Cells m) := ⟨fun l ↦ ⟨0,hm l⟩⟩
  letI : Nonempty (Obs m rep) := ⟨(fun l ↦ ⟨0,hm l⟩,⟨0,hrep⟩)⟩
  have hN : (Fintype.card (Obs m rep) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : profileEnergy m rep x≠0 := (mul_pos (by exact_mod_cast Fintype.card_pos) hx2).ne'
  have hsum : (∑ i : Obs m rep, x i.2)=0 := by rw [column_sum,hx,mul_zero]
  ext f g
  rcases f with ⟨⟩ | ⟨⟩ <;> rcases g with ⟨⟩ | ⟨⟩
  · change (∑ _i : Obs m rep, (1/(Fintype.card (Obs m rep) : ℝ))*1)=1
    simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ hN]
  · change (∑ i : Obs m rep, (1/(Fintype.card (Obs m rep) : ℝ))*x i.2)=0
    rw [← Finset.mul_sum,hsum,mul_zero]
  · change (∑ i : Obs m rep, (x i.2/profileEnergy m rep x)*1)=0
    simp only [mul_one,← Finset.sum_div,hsum,zero_div]
  · change (∑ i : Obs m rep, (x i.2/profileEnergy m rep x)*x i.2)=1
    simp only [div_mul_eq_mul_div,← pow_two,← Finset.sum_div,column_energy,div_self hB]

/-- The resulting fitted-data matrix is symmetric, hence orthogonal. -/
theorem averages_symmetric (m : L → ℕ) (rep : ℕ) (x : Fin rep → ℝ) :
    (BalancedFixedSpace.design (within m rep x)*averages m rep x).transpose=
      BalancedFixedSpace.design (within m rep x)*averages m rep x := by
  ext i j
  simp [Matrix.mul_apply,Matrix.transpose_apply,BalancedFixedSpace.design,Matrix.fromCols,
    BalancedFixedSpace.intercept,within,averages,Fintype.sum_sum_type]
  <;> ring

/-- Actual OLS coefficients are the native grand-mean and profile averages. -/
theorem estimator (m : L → ℕ) (hm : ∀ l, 0 < m l) (rep : ℕ) (hrep : 0 < rep)
    (x : Fin rep → ℝ) (hx : ∑ j, x j=0) (hx2 : 0 < ∑ j, (x j)^2) (l : L) :
    GLSProjections.estimator (BalancedFixedSpace.design (within m rep x)) 1=averages m rep x := by
  let D := BalancedFixedSpace.design (within m rep x)
  let A := averages m rep x
  have hD := OmittedSlopeGeometry.design_injective m hm rep hrep x hx hx2 l
  have hj : D*A*D=D := by rw [Matrix.mul_assoc,averages_left_inverse m hm rep hrep x hx hx2,Matrix.mul_one]
  have hr := GeneralProjection.penrose_residual_eq D A hj (averages_symmetric m rep x)
  have hp : D*A=fixedProjection D := by rw [fixedProjection,← hr]; abel
  have he := (InvariantGLS.ols_projection D hD).trans hp.symm
  ext f i
  have hh := congrArg (fun M : Matrix (Obs m rep) (Obs m rep) ℝ ↦ fun j ↦ M j i) he
  have hv : D *ᵥ (fun f ↦ GLSProjections.estimator D 1 f i)=D *ᵥ (fun f ↦ A f i) := hh
  exact congrFun (hD hv) f
end RepeatedProfileOLS
end ResidualProcesses

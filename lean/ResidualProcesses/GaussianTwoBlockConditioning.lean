import ResidualProcesses.GaussianConditioning
import ResidualProcesses.GaussianSubspaces

/-! Two independent Gaussian blocks retain independent uniform directions
when both radii and a jointly independent original summary are conditioned
on. This general probability step is used for omitted-slope diagnostics. -/
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace GaussianTwoBlockConditioning
open GaussianConditioning GaussianPolar ConditionalParameterMaps
variable {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace C]

/-- Extract independence and both marginals from a product joint law. -/
theorem product_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → A) (V : Ω → B) (hU : Measurable U) (hV : Measurable V)
    (ν : Measure A) (μ : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hj : P.map (fun ω ↦ (U ω,V ω))=ν.prod μ) :
    IndepFun U V P ∧ HasLaw U ν P ∧ HasLaw V μ P := by
  have hu : P.map U=ν := by
    have hh := congrArg (fun η : Measure (A × B) ↦ η.map Prod.fst) hj
    rw [Measure.map_map measurable_fst (hU.prodMk hV),Measure.map_fst_prod,measure_univ,one_smul] at hh
    exact hh
  have hv : P.map V=μ := by
    have hh := congrArg (fun η : Measure (A × B) ↦ η.map Prod.snd) hj
    rw [Measure.map_map measurable_snd (hU.prodMk hV),Measure.map_snd_prod,measure_univ,one_smul] at hh
    exact hh
  refine ⟨?_,⟨hU.aemeasurable,hu⟩,⟨hV.aemeasurable,hv⟩⟩
  apply (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mpr
  rw [hu,hv,hj]

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
noncomputable def polar (G : EuclideanSpace ℝ ι) := radiusDirection (nonzeroVersion G)

theorem polar_measurable : Measurable (polar (ι := ι)) :=
  radius_direction_measurable.comp nonzero_version_measurable

/-- A Gaussian block's direction is independent of its observed radius and
an arbitrary independent summary on the same sampling space. -/
theorem polar_summary (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → A) (G : Ω → EuclideanSpace ℝ ι)
    (hU : Measurable U) (hG : Measurable G)
    (hl : HasLaw G (stdGaussian (EuclideanSpace ℝ ι)) P) (hi : IndepFun U G P) :
    IndepFun (fun ω ↦ (U ω,(polar (G ω)).1)) (fun ω ↦ (polar (G ω)).2) P ∧
      HasLaw (fun ω ↦ (polar (G ω)).2) (surfaceProbability (ι := ι)) P := by
  have hh := product_joint P _ _ (hU.prodMk ((polar_measurable.comp hG).fst))
    ((polar_measurable.comp hG).snd) ((P.map U).prod (radiusLaw (ι := ι)))
    (surfaceProbability (ι := ι)) (original_summary_polar_joint P U G hU hG hl hi)
  exact ⟨hh.1,hh.2.2⟩

/-- Both directions jointly factor from the original summary and both
radii; no conditional direction law is supplied as a premise. -/
theorem two_block_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → A) (G : Ω → EuclideanSpace ℝ ι) (H : Ω → EuclideanSpace ℝ κ)
    (hU : Measurable U) (hG : Measurable G) (hH : Measurable H)
    (hlG : HasLaw G (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hlH : HasLaw H (stdGaussian (EuclideanSpace ℝ κ)) P)
    (hi : IndepFun U (fun ω ↦ (G ω,H ω)) P) (hiGH : IndepFun G H P) :
    let S := fun ω ↦ ((U ω,(polar (H ω)).1),(polar (G ω)).1)
    P.map (fun ω ↦ (S ω,((polar (G ω)).2,(polar (H ω)).2)))=
      (P.map S).prod ((surfaceProbability (ι := ι)).prod (surfaceProbability (ι := κ))) := by
  dsimp only
  let S := fun ω ↦ ((U ω,(polar (H ω)).1),(polar (G ω)).1)
  have hpG : Measurable (fun ω ↦ polar (G ω)) := polar_measurable.comp hG
  have hpH : Measurable (fun ω ↦ polar (H ω)) := polar_measurable.comp hH
  have hS : Measurable S := (hU.prodMk hpH.fst).prodMk hpG.fst
  have hUH := GaussianSubspaces.independent_regroup U G H hU hG hH hi hiGH
  have hdH := polar_summary P (fun ω ↦ (U ω,G ω)) H (hU.prodMk hG) hH hlH hUH
  have hi' : IndepFun U (fun ω ↦ (H ω,G ω)) P := hi.comp measurable_id measurable_swap
  have hUG := GaussianSubspaces.independent_regroup U H G hU hH hG hi' hiGH.symm
  have hUrG : IndepFun (fun ω ↦ (U ω,(polar (H ω)).1)) G P :=
    hUG.comp (measurable_fst.prodMk (polar_measurable.fst.comp measurable_snd)) measurable_id
  have hdG := polar_summary P (fun ω ↦ (U ω,(polar (H ω)).1)) G
    (hU.prodMk hpH.fst) hG hlG hUrG
  have hdH' : IndepFun (fun ω ↦ (S ω,(polar (G ω)).2)) (fun ω ↦ (polar (H ω)).2) P := by
    exact hdH.1.comp
      (((measurable_fst.fst.prodMk measurable_snd).prodMk
        (polar_measurable.fst.comp measurable_fst.snd)).prodMk
        (polar_measurable.snd.comp measurable_fst.snd)) measurable_id
  have hlS := hdG.1.hasLaw_prod (hasLaw_map hS.aemeasurable) hdG.2
  have hj := hdH'.hasLaw_prod hlS hdH.2
  have ha := (measurePreserving_prodAssoc (P.map S) (surfaceProbability (ι := ι))
    (surfaceProbability (ι := κ))).hasLaw.comp hj
  exact ha.map_eq

/-- Any measurable fit, scale or statistic depending only on the summary
and both radii has the exact two-sphere conditional simulation kernel. -/
theorem two_block_conditional (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → A) (G : Ω → EuclideanSpace ℝ ι) (H : Ω → EuclideanSpace ℝ κ)
    (hU : Measurable U) (hG : Measurable G) (hH : Measurable H)
    (hlG : HasLaw G (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hlH : HasLaw H (stdGaussian (EuclideanSpace ℝ κ)) P)
    (hi : IndepFun U (fun ω ↦ (G ω,H ω)) P) (hiGH : IndepFun G H P)
    (g : (A × Set.Ioi (0 : ℝ)) × Set.Ioi (0 : ℝ) → C) (hg : Measurable g)
    (f : C × (Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × Metric.sphere (0 : EuclideanSpace ℝ κ) 1) → B)
    (hf : Measurable f) :
    let S := fun ω ↦ g ((U ω,(polar (H ω)).1),(polar (G ω)).1)
    (P.map (fun ω ↦ (S ω,f (S ω,((polar (G ω)).2,(polar (H ω)).2))))).IsCondKernel
      (parameterMap (Kernel.const C ((surfaceProbability (ι := ι)).prod (surfaceProbability (ι := κ)))) f hf) := by
  dsimp only
  let S := fun ω ↦ ((U ω,(polar (H ω)).1),(polar (G ω)).1)
  let D := fun ω ↦ ((polar (G ω)).2,(polar (H ω)).2)
  have hS : Measurable S := (hU.prodMk (polar_measurable.comp hH).fst).prodMk (polar_measurable.comp hG).fst
  have hD : Measurable D := (polar_measurable.comp hG).snd.prodMk (polar_measurable.comp hH).snd
  have hj := congrArg (fun ν ↦ ν.map (Prod.map g id)) (two_block_joint P U G H hU hG hH hlG hlH hi hiGH)
  rw [Measure.map_map (hg.prodMap measurable_id) (hS.prodMk hD),← Measure.map_prod_map _ _ hg measurable_id,Measure.map_id] at hj
  change P.map (fun ω ↦ (g (S ω),D ω))=((P.map S).map g).prod
    ((surfaceProbability (ι := ι)).prod (surfaceProbability (ι := κ))) at hj
  have hk := parameter_conditional ((P.map S).map g)
    ((surfaceProbability (ι := ι)).prod (surfaceProbability (ι := κ))) f hf
  rw [← hj] at hk
  rw [Measure.map_map (f := fun ω ↦ (g (S ω),D ω)) (g := fun p ↦ (p.1,f p))
    (by fun_prop) (by fun_prop)] at hk
  exact hk
end GaussianTwoBlockConditioning
end ResidualProcesses

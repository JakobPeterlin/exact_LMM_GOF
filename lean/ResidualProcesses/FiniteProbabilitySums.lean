import ResidualProcesses.LikelihoodPrediction

/-! Finite sums of outer-probability errors without measurability or
independence assumptions, including an empty fixed index set. -/

open MeasureTheory Filter Topology
set_option autoImplicit false

namespace ResidualProcesses
namespace FiniteProbabilitySums

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]

theorem small_sum (P : ℕ → Measure Ω) (X : J → ℕ → Ω → ℝ)
    (hX : ∀ j, StochasticBounds.Small P (X j)) :
    StochasticBounds.Small P (fun n ω ↦ ∑ j, X j n ω) := by
  have hs (s : Finset J) : StochasticBounds.Small P (fun n ω ↦ ∑ j ∈ s, X j n ω) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        ShrinkingProbabilityBounds.deterministic_small P (fun _ ↦ 0) tendsto_const_nhds
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using StochasticBounds.small_add P _ _ (hX j) ih
  exact hs Finset.univ

end FiniteProbabilitySums
end ResidualProcesses

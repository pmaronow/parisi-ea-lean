module
public import Parisi.MixedPairs.Statements.Expectation
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

namespace Parisi.MixedPairs.Proofs

open MeasureTheory

private theorem sq_integral_le_integral_sq {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (w : X → ℝ) (hw : Integrable w μ)
    (hw2 : Integrable (fun x => w x ^ 2) μ) :
    (∫ x, w x ∂μ) ^ 2 ≤ ∫ x, w x ^ 2 ∂μ := by
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := Even.convexOn_pow even_two
  exact hc.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hw hw2

public theorem MixedPairsSquareIntegral : Parisi.MixedPairsSquareIntegralStatement := by
  intro X _ μ _ f g h hf hg hh hfgh
  have hw : Integrable (fun x => f x - g x) μ := hf.sub hg
  have hsq : Integrable (fun x => (f x - g x) ^ 2) μ := by
    refine Integrable.mono' hh ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact hw.aestronglyMeasurable.pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hfgh x
  have key : (∫ x, (f x - g x) ∂μ) ^ 2 ≤ ∫ x, (f x - g x) ^ 2 ∂μ :=
    sq_integral_le_integral_sq μ (fun x => f x - g x) hw hsq
  rw [integral_sub hf hg] at key
  exact key.trans (integral_mono hsq hh (fun x => hfgh x))

end Parisi.MixedPairs.Proofs

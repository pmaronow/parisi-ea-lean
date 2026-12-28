module
public import Parisi.PinProducts.Statements.Integration

namespace Parisi.PinProducts.Proofs

open MeasureTheory

private lemma bdd_integrable {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X → ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    Integrable g μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) hg.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hb x

public theorem PPMarkedSum : Parisi.PPMarkedSumStatement := by
  intro X I _ _ μ _ f a R F hf hF
  have hint : ∀ l, Integrable (f l) μ := fun l =>
    bdd_integrable μ (f l) (hf l).1 (hf l).2
  have hFfun : F = fun x => ∑ l, a l * f l x := funext fun x => (hF x).symm
  have hFint : Integrable F μ := by
    rw [hFfun]
    exact integrable_finsetSum _ fun l _ => (hint l).const_mul (a l)
  have hI : ∫ x, F x ∂μ = ∑ l, a l * ∫ x, f l x ∂μ := by
    rw [hFfun, integral_finsetSum _ fun l _ => (hint l).const_mul (a l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact integral_const_mul (a l) (f l)
  refine ⟨hFint, ?_⟩
  rw [hI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end Parisi.PinProducts.Proofs

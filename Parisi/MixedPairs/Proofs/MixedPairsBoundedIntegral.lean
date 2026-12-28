module
public import Parisi.MixedPairs.Statements.Expectation

namespace Parisi.MixedPairs.Proofs

open MeasureTheory

private lemma ae_norm_le_of_forall {X : Type} [MeasurableSpace X] (μ : Measure X)
    (M : ℝ) (f : X → ℝ) (hf : ∀ x, |f x| ≤ M) : ∀ᵐ x ∂μ, ‖f x‖ ≤ M :=
  Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hf x

public theorem MixedPairsBoundedIntegral : Parisi.MixedPairsBoundedIntegralStatement := by
  unfold Parisi.MixedPairsBoundedIntegralStatement
  intro X _ μ _ M f hfb
  unfold Parisi.mixedPairsBounded at hfb
  obtain ⟨hmeas, hbound⟩ := hfb
  have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := ae_norm_le_of_forall μ M f hbound
  have hint : Integrable f μ :=
    Integrable.mono' (integrable_const M) hmeas.aestronglyMeasurable hae
  refine ⟨hint, ?_⟩
  have h := norm_integral_le_of_norm_le_const hae
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
  exact h

end Parisi.MixedPairs.Proofs

module
public import Parisi.NeighborPair.Statements.Averages

namespace Parisi.NeighborPair.Proofs

open MeasureTheory

private lemma npPB_norm_ae {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (hb : ∀ x, |f x| ≤ 1) : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 :=
  Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hb x)

public theorem npProbabilityBound : Parisi.npProbabilityBoundStatement := by
  intro X inst P f hf hb
  have hae : ∀ᵐ x ∂P.toMeasure, ‖f x‖ ≤ 1 := npPB_norm_ae P.toMeasure f hb
  refine ⟨Integrable.of_bound hf.aestronglyMeasurable 1 hae, ?_⟩
  have h := norm_integral_le_of_norm_le_const hae
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

end Parisi.NeighborPair.Proofs

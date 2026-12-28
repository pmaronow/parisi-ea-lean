module
public import Parisi.TaylorExpansion.Statements.Expectation

namespace Parisi.TaylorExpansion.Proofs

open MeasureTheory

private theorem norm_integral_le_of_bounded_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (c : ℝ)
    (hf : ∀ x, |f x| ≤ c) :
    ‖∫ x, f x ∂μ‖ ≤ c := by
  have h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c :=
    Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x
  have h2 := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := c) h
  simpa using h2

public theorem TayDominated : Parisi.TayDominatedStatement := by
  intro d L hamb G U hU hm hb
  obtain ⟨c, hc⟩ := hb
  have : IsProbabilityMeasure (Parisi.Spatial.ambient d L) := hamb.2
  have h1 : ∀ ω, Integrable U (Parisi.replicas (G ω)).toMeasure := by
    intro ω
    refine Integrable.of_bound hU.aestronglyMeasurable c
      (Filter.Eventually.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs]
    exact hc σ
  refine ⟨h1, Integrable.of_bound hm.aestronglyMeasurable c
    (Filter.Eventually.of_forall fun ω => ?_)⟩
  exact norm_integral_le_of_bounded_prob (Parisi.replicas (G ω)).toMeasure U c hc

end Parisi.TaylorExpansion.Proofs

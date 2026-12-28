module
public import Parisi.Stability.Statements.Moment

namespace Parisi.Stability.Proofs

open MeasureTheory

private lemma measurable_embed_aux : Measurable Parisi.embed := by
  unfold Parisi.embed
  exact Measurable.subtype_mk measurable_subtype_coe

private lemma measurable_entry_aux : Measurable (fun R : Parisi.Arr => R 0 1) :=
  (measurable_pi_apply 1).comp (measurable_pi_apply 0)

private lemma pushforward_entry_aux (ν : Parisi.OrderLaw) (P : Parisi.Law Parisi.Arr)
    (h : Parisi.IsCascade ν P) :
    P.toMeasure.map (fun R : Parisi.Arr => R 0 1) = ν.toMeasure.map Parisi.embed := by
  rw [← ProbabilityMeasure.toMeasure_map, h.2.2.2]
  rfl

public theorem stabilityMarginal : Parisi.stabilityMarginalStatement := by
  refine ⟨measurable_embed_aux, measurable_entry_aux, ?_⟩
  intro ν P h
  have hcoe : Measurable (fun x : Parisi.Signed => x.val) := measurable_subtype_coe
  have h1 : (∫ R, (R 0 1).val ∂P.toMeasure) =
      ∫ x : Parisi.Signed, x.val ∂(P.toMeasure.map fun R : Parisi.Arr => R 0 1) :=
    (integral_map measurable_entry_aux.aemeasurable hcoe.aestronglyMeasurable).symm
  rw [h1, pushforward_entry_aux ν P h,
    integral_map measurable_embed_aux.aemeasurable hcoe.aestronglyMeasurable]
  unfold Parisi.moment
  simp only [pow_one]
  rfl

end Parisi.Stability.Proofs

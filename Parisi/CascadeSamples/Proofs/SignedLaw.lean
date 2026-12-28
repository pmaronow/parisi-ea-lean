module
public import Parisi.CascadeSamples.Statements.Marginal

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory

private lemma proj01_measurable :
    Measurable (fun R : Parisi.Arr => R 0 1) :=
  (measurable_pi_apply 1).comp (measurable_pi_apply 0)

private lemma embed_measurable : Measurable Parisi.embed :=
  Measurable.subtype_mk measurable_subtype_coe

public theorem SignedLaw : Parisi.CascadeSamples.SignedLawStatement := by
  unfold Parisi.CascadeSamples.SignedLawStatement
  intro P ν h
  apply MeasureTheory.ProbabilityMeasure.toMeasure_injective
  unfold Parisi.onSigned
  simp only [MeasureTheory.ProbabilityMeasure.toMeasure_map]
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have e1 : ∫ x, g x ∂(P.toMeasure.map (fun R : Parisi.Arr => R 0 1))
      = ∫ R, g (R 0 1) ∂P.toMeasure :=
    integral_map proj01_measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable
  have e2 : ∫ x, g x ∂(ν.toMeasure.map Parisi.embed)
      = ∫ x, g (Parisi.embed x) ∂ν.toMeasure :=
    integral_map embed_measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable
  rw [e1, e2]
  exact h ⟨g, g.continuous⟩

end Parisi.CascadeSamples.Proofs

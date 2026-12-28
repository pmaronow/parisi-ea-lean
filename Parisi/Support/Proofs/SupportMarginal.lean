module
public import Parisi.Support.Statements.Recurrence

namespace Parisi.Support.Proofs

open MeasureTheory

private theorem supportEmbed_measurable : Measurable Parisi.embed := by
  unfold Parisi.embed
  exact Measurable.subtype_mk measurable_subtype_coe

private theorem supportPair_measurable :
    Measurable (fun R : Parisi.Arr => R 0 1) :=
  (measurable_pi_apply 1).comp (measurable_pi_apply 0)

private theorem supportPair_map_eq (ν : Parisi.OrderLaw) (Λ : Parisi.Law Parisi.Arr)
    (hc : Parisi.IsCascade ν Λ) :
    Λ.toMeasure.map (fun R : Parisi.Arr => R 0 1) = (Parisi.onSigned ν).toMeasure :=
  congrArg ProbabilityMeasure.toMeasure hc.2.2.2

public theorem SupportMarginal : Parisi.SupportMarginalStatement := by
  refine ⟨supportEmbed_measurable, supportPair_measurable, ?_⟩
  intro ν Λ hc f
  have key : ∫ x, f x ∂(Parisi.onSigned ν).toMeasure =
      ∫ R, f (R 0 1) ∂Λ.toMeasure := by
    rw [← supportPair_map_eq ν Λ hc]
    exact integral_map supportPair_measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  unfold Parisi.supportValue
  exact key.symm

end Parisi.Support.Proofs

public theorem Parisi.SupportMarginal : Parisi.SupportMarginalStatement :=
  Parisi.Support.Proofs.SupportMarginal

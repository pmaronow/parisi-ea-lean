module
public import Parisi.Lower.Statements.Tests

namespace Parisi.Lower.Proofs

open MeasureTheory Parisi

private lemma measurable_corner : Measurable (fun R : Arr => R 0 1) :=
  (measurable_pi_apply 1).comp (measurable_pi_apply 0)

private lemma measurable_embed' : Measurable (Parisi.embed) :=
  Measurable.subtype_mk measurable_subtype_coe

private lemma continuous_sq_signed : Continuous (fun x : Signed => x.val ^ 2) :=
  continuous_subtype_val.pow 2

private lemma continuous_sq_unit : Continuous (fun q : UnitQ => q.val ^ 2) :=
  continuous_subtype_val.pow 2

private lemma integrable_sq_unit (ν : OrderLaw) :
    Integrable (fun q : UnitQ => q.val ^ 2) ν.toMeasure :=
  continuous_sq_unit.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_sq_map_corner (P : Law Arr) :
    ∫ x : Signed, x.val ^ 2 ∂(P.toMeasure.map (fun R : Arr => R 0 1)) =
      ∫ R, (R 0 1).val ^ 2 ∂P.toMeasure :=
  integral_map measurable_corner.aemeasurable
    continuous_sq_signed.aestronglyMeasurable

private lemma integral_sq_map_embed (ν : OrderLaw) :
    ∫ x : Signed, x.val ^ 2 ∂(ν.toMeasure.map Parisi.embed) =
      ∫ q, q.val ^ 2 ∂ν.toMeasure :=
  integral_map measurable_embed'.aemeasurable
    continuous_sq_signed.aestronglyMeasurable

public theorem LowerSquareMarginal : Parisi.LowerSquareMarginalStatement := by
  intro ν P h
  have hmeas : P.toMeasure.map (fun R : Arr => R 0 1) = ν.toMeasure.map Parisi.embed := by
    have h' := congrArg ProbabilityMeasure.toMeasure h
    simpa only [ProbabilityMeasure.toMeasure_map, Parisi.onSigned] using h'
  have key : ∫ q, q.val ^ 2 ∂ν.toMeasure = ∫ R, (R 0 1).val ^ 2 ∂P.toMeasure := by
    rw [← integral_sq_map_embed ν, ← integral_sq_map_corner P, hmeas]
  exact ⟨integrable_sq_unit ν, key.symm⟩

end Parisi.Lower.Proofs

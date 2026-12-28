module
public import Parisi.TorusProfile.Statements.Translation

namespace Parisi.TorusProfile.Proofs

private lemma tpLawMap_coe_measurable (X : Type) [MeasurableSpace X] (S : X → X)
    (hS : Measurable S) :
    Measurable (fun P : MeasureTheory.ProbabilityMeasure X => (P : MeasureTheory.Measure X).map S) :=
  (MeasureTheory.Measure.measurable_map S hS).comp measurable_subtype_coe

public theorem tpLawMeasurable : Parisi.tpLawMeasurableStatement := by
  intro X _ S hS
  exact Measurable.subtype_mk (tpLawMap_coe_measurable X S hS)

end Parisi.TorusProfile.Proofs

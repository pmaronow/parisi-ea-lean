module
public import Parisi.Retention.Statements.Measurable

namespace Parisi.Retention.Proofs

open MeasureTheory

private theorem retentionLawMap_mass {Ω Z Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace Z] [MeasurableSpace Y]
    (ν : Parisi.Law Z) (f : Ω × Z → Y) (hf : Measurable f) (x : Ω)
    {B : Set Y} (hB : MeasurableSet B) :
    ((ν.map (fun z => f (x, z)) : ProbabilityMeasure Y) : Measure Y) B =
      ν.toMeasure (Prod.mk x ⁻¹' (f ⁻¹' B)) := by
  have hg : Measurable (fun z => f (x, z)) := hf.comp measurable_prodMk_left
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hB]
  rfl

public theorem retentionLawMap : Parisi.retentionLawMapStatement := by
  intro Ω Z Y _ _ _ ν f hf
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  convert measurable_measure_prodMk_left (ν := ν.toMeasure) (hf hB) using 1
  exact funext fun x => retentionLawMap_mass ν f hf x hB

end Parisi.Retention.Proofs

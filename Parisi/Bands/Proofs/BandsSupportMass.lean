module
public import Parisi.Bands.Statements.Threshold

namespace Parisi.Bands.Proofs

open MeasureTheory Set

public theorem BandsSupportMass : Parisi.BandsSupportMassStatement := by
  intro G H hsupp U hU hH
  obtain ⟨x, hxU, hxH⟩ := Measure.nonempty_inter_support_of_pos hH
  have hxG : x ∈ G.toMeasure.support := by
    rw [hsupp]
    exact hxH
  have hpos : 0 < G.toMeasure U :=
    (Measure.mem_support_iff_forall x).1 hxG U (hU.mem_nhds hxU)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

end Parisi.Bands.Proofs

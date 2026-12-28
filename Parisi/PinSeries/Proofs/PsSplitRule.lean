module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory

public theorem PsSplitRule : Parisi.PsSplitRuleStatement := by
  unfold Parisi.PsSplitRuleStatement Parisi.PsSplitStatement
  intro hProj hReorder hJoin d L r

  have hR := hReorder (Parisi.Features (Parisi.Torus d L) → ℝ)
    (Parisi.Law (Parisi.Spatial.Leaves d)) (Parisi.Cascade.Marks (Parisi.Spatial.depth d) (Parisi.Spatial.Vec d L))
    (Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure
    (Parisi.Cascade.weightLaw (Parisi.Spatial.exponent d)).toMeasure
    (Parisi.Cascade.markLaw (r := Parisi.Spatial.depth d)
      (fun _ => Parisi.iid (Parisi.Torus d L))).toMeasure

  have hG := (MeasurePreserving.id
    (Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure).prod (hProj d L r)
  have hP := (MeasurePreserving.id
    (Parisi.Cascade.weightLaw (Parisi.Spatial.exponent d)).toMeasure).prod hG

  have hJ := (MeasurePreserving.id
    (Parisi.Cascade.weightLaw (Parisi.Spatial.exponent d)).toMeasure).prod
    (hJoin (Parisi.Features (Parisi.Torus d L)) (Parisi.PsIndex d L r))
  exact hJ.comp (hP.comp hR)

end Parisi.PinSeries.Proofs

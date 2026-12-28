module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

open MeasureTheory

public theorem profileFlattenMap : Parisi.profileFlattenMapStatement := by
  unfold Parisi.profileFlattenMapStatement
  intro X Y _ _ P k hk
  have hg : Measurable (fun G : Law Y => G.toMeasure) := measurable_subtype_coe
  show (P.map k).toMeasure.bind (fun G => G.toMeasure) = P.toMeasure.bind fun x => (k x).toMeasure
  rw [ProbabilityMeasure.toMeasure_map, Measure.bind, Measure.bind, Measure.map_map hg hk]
  rfl

end Parisi.Profile.Proofs

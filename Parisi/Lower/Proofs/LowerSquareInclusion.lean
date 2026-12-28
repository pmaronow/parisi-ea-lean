module
public import Parisi.Lower.Statements.Tests

namespace Parisi.Lower.Proofs

open MeasureTheory ProbabilityTheory Filter Set Topology

public theorem LowerSquareInclusion : Parisi.LowerSquareInclusionStatement := by
  unfold Parisi.LowerSquareInclusionStatement
  intro C P hemb hid
  unfold Parisi.Local.secondTest
  rw [ProbabilityMeasure.toMeasure_map, hemb.integral_map]
  refine integral_congr_ae (ae_of_all _ fun R => ?_)
  simp only [hid]

end Parisi.Lower.Proofs

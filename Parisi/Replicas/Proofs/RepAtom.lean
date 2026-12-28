module
public import Parisi.Replicas.Statements.Cylinders

namespace Parisi.Replicas.Proofs

open MeasureTheory

public theorem RepAtom : Parisi.RepAtomStatement := by
  unfold Parisi.RepAtomStatement
  intro V A hmeas hfib G n s
  simp only [measureReal_def]
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hmeas (measurableSet_singleton _),
    hfib]

end Parisi.Replicas.Proofs

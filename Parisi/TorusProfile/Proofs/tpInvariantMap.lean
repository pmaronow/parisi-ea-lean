module
public import Parisi.TorusProfile.Statements.Translation

namespace Parisi.TorusProfile.Proofs

open MeasureTheory

public theorem tpInvariantMap : Parisi.tpInvariantMapStatement := by
  intro X Y _ _ P U f M hU hf hM hMf
  refine ProbabilityMeasure.toMeasure_injective ?_
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hM hf]
  have hcomp : M ∘ f = f ∘ U := funext hMf
  rw [hcomp, ← Measure.map_map hf hU.measurable, hU.map_eq]

end Parisi.TorusProfile.Proofs

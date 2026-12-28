module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

open MeasureTheory

public theorem ALCombination : Parisi.ALCombinationStatement := by
  intro p d L F G H hF hG hH a b c σ
  have h1 := ((hF σ).const_mul a).add ((hG σ).const_mul b)
  have h2 := h1.add ((hH σ).const_mul c)
  refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

end Parisi.AuxLevel.Proofs

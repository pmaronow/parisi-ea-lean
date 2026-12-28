module
public import Parisi.AtomicApproximation.Statements.Grids

namespace Parisi.AtomicApproximation.Proofs

open MeasureTheory Set

public theorem TopMass : Parisi.AtomicApproximation.TopMassStatement := by
  intro ν r q hq hae
  have hset : Iic (q (Fin.last r)) =ᵐ[ν.toMeasure] (univ : Set _) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hae] with x hx
    rcases Set.mem_range.mp hx with ⟨k, rfl⟩
    exact iff_of_true (Set.mem_Iic.mpr (hq (Fin.le_last k))) (Set.mem_univ _)
  rw [measureReal_congr hset, probReal_univ]

end Parisi.AtomicApproximation.Proofs

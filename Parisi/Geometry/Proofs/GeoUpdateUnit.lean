module
public import Parisi.Geometry.Statements.Paths

namespace Parisi.Geometry.Proofs

public theorem GeoUpdateUnit : Parisi.GeoUpdateUnitStatement := by
  intro d R c hc x i a h
  unfold Parisi.geoSum
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Function.update_self]
    exact h
  · intro j _ hj
    rw [Function.update_of_ne hj, hc]

end Parisi.Geometry.Proofs

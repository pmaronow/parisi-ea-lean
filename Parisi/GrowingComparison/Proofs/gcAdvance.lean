module
public import Parisi.GrowingComparison.Statements.Iteration

namespace Parisi.GrowingComparison.Proofs

private theorem countAt_succ_enlarge (c m j : ℕ) :
    Parisi.Spatial.countAt c m (j+1) =
      Parisi.Spatial.enlarge c m (Parisi.Spatial.countAt c m j) := by
  unfold Parisi.Spatial.countAt Parisi.Spatial.enlarge
  ring

private theorem radiusAt_succ_grow (c m j : ℕ) :
    Parisi.Spatial.radiusAt c m (j+1) =
      Parisi.Spatial.growRadius c m (Parisi.Spatial.radiusAt c m j) := rfl

public theorem gcAdvance : Parisi.gcAdvanceStatement := by
  unfold Parisi.gcAdvanceStatement
  intro p d L B c m j D w'
  have h1 := countAt_succ_enlarge c m j
  have h2 := radiusAt_succ_grow c m j
  unfold Parisi.Spatial.comparisonRHS Parisi.gcPath
  rw [h1, h2]

end Parisi.GrowingComparison.Proofs

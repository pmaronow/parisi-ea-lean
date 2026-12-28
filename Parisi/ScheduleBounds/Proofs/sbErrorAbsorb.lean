module
public import Parisi.ScheduleBounds.Statements.Iteration

namespace Parisi.ScheduleBounds.Proofs

private theorem sbErrorAbsorb_aux (t z : ℝ) (ht : 2 ≤ t) :
    4 * t ^ z ≤ t ^ (z + 2) := by
  have h0 : 0 < t := by linarith
  have hz : 0 ≤ t ^ z := Real.rpow_nonneg h0.le z
  have hsplit : t ^ (z + 2) = t ^ z * t ^ (2 : ℝ) := Real.rpow_add h0 z 2
  have htwo : t ^ (2 : ℝ) = t ^ 2 := Real.rpow_two t
  have h4 : (4 : ℝ) ≤ t ^ 2 := by nlinarith
  rw [hsplit, htwo]
  nlinarith

public theorem sbErrorAbsorb : Parisi.sbErrorAbsorbStatement := by
  intro t z ht
  exact sbErrorAbsorb_aux t z ht

end Parisi.ScheduleBounds.Proofs

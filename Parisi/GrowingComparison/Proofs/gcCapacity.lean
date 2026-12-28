module
public import Parisi.GrowingComparison.Statements.Iteration

namespace Parisi.GrowingComparison.Proofs

private theorem gcCap_one_le {a : ℝ} {A : ℕ} {d : Dim} (hA : 1 ≤ A)
    (h4 : 4 ≤ Parisi.Spatial.order a d) :
    1 ≤ A * Parisi.Spatial.order a d ^ 4 := by
  have hpow : 0 < Parisi.Spatial.order a d ^ 4 := pow_pos (by omega) 4
  have hpos : 0 < A * Parisi.Spatial.order a d ^ 4 := Nat.mul_pos (by omega) hpow
  exact Nat.succ_le_of_lt hpos

private theorem gcCap_double_lt {a : ℝ} {A : ℕ} {d : Dim}
    (h : 2 * A * Parisi.Spatial.order a d ^ 4 < d.val) :
    A * Parisi.Spatial.order a d ^ 4 + A * Parisi.Spatial.order a d ^ 4 < d.val := by
  have e : A * Parisi.Spatial.order a d ^ 4 + A * Parisi.Spatial.order a d ^ 4
      = 2 * A * Parisi.Spatial.order a d ^ 4 := by ring
  rw [e]
  exact h

public theorem gcCapacity : Parisi.gcCapacityStatement := by
  intro a c A d hA hS
  obtain ⟨hmr, hlt, -⟩ := hS
  have h4 : 4 ≤ Parisi.Spatial.order a d := hmr.1
  unfold Parisi.gcCap
  exact ⟨gcCap_one_le hA h4, gcCap_double_lt hlt⟩

end Parisi.GrowingComparison.Proofs

module
public import Parisi.Factor.Statements.Field

namespace Parisi.Factor.Proofs

public theorem faEnergySum : Parisi.faEnergySumStatement := by
  unfold Parisi.faEnergySumStatement
  intro V _ _ p C z d hd hinc
  calc (∑ i, d i ^ 2)
      ≤ ∑ i, p.t * C.val * ∑ j, Parisi.faBond z i j ^ 2 :=
        Finset.sum_le_sum (fun i _ => hd i)
    _ = p.t * C.val * ∑ i, ∑ j, Parisi.faBond z i j ^ 2 := by
        simp only [Finset.mul_sum]
    _ = p.t * C.val * (2 * ∑ e : Parisi.Edge V, z (Sum.inr e) ^ 2) := by
        rw [hinc]
    _ = 2 * p.t * C.val * ∑ e : Parisi.Edge V, z (Sum.inr e) ^ 2 := by
        ring

end Parisi.Factor.Proofs

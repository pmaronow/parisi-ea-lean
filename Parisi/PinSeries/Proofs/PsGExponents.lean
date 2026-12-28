module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

public theorem PsGExponents : Parisi.PsGExponentsStatement := by
  unfold Parisi.PsGExponentsStatement
  intro A m n hA hm hn
  have hm1 : 1 ≤ m := by omega
  have h3 : A * m ^ 3 ≤ A * m ^ 4 :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) (by omega))
  have hpos : 0 < A * m ^ 4 := Nat.mul_pos (by omega) (pow_pos (by omega) 4)
  have h100 : 100 * A * m ^ 4 = 100 * (A * m ^ 4) := Nat.mul_assoc 100 A (m ^ 4)
  rw [h100]
  generalize A * m ^ 3 = u at *
  generalize A * m ^ 4 = t at *
  omega

end Parisi.PinSeries.Proofs

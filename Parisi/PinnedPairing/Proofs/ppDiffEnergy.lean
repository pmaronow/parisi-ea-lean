module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

private theorem sq_sub_le_two_mul_sq_add (a b : ℝ) :
    (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private theorem sum_sq_shift {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) (Y : Parisi.Spatial.Vec d L) :
    ∑ x : Parisi.Torus d L, Y (x + s) ^ 2 = ∑ x : Parisi.Torus d L, Y x ^ 2 :=
  Equiv.sum_comp (Equiv.addRight s) (fun x => Y x ^ 2)

public theorem ppDiffEnergy : Parisi.ppDiffEnergyStatement := by
  intro d L s Y
  have hshift := sum_sq_shift s Y
  have hle : ∑ x : Parisi.Torus d L, (Y x - Y (x + s)) ^ 2 ≤
      ∑ x : Parisi.Torus d L, (2 * Y x ^ 2 + 2 * Y (x + s) ^ 2) :=
    Finset.sum_le_sum fun x _ => sq_sub_le_two_mul_sq_add _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift] at hle
  simp only [Parisi.Spatial.sizeSq, Parisi.Spatial.diff]
  linarith

end Parisi.PinnedPairing.Proofs

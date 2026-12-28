module
public import Parisi.TorusProfile.Statements.Rows

namespace Parisi.TorusProfile.Proofs

private theorem card_neighbors_cast {d : Dim} {L : Side} (x : Torus d L)
    (hcard : (neighbors x).val.card = 2 * d.val) :
    (((neighbors x).val.card : ℕ) : ℝ) = 2 * (d.val : ℝ) := by
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]

public theorem tpRowWindow : Parisi.tpRowWindowStatement := by
  intro d L x hcard hrow hwin σ i j
  have hden := card_neighbors_cast x hcard
  rw [hwin σ i j, hden]
  exact hrow (Parisi.u σ i j)

end Parisi.TorusProfile.Proofs

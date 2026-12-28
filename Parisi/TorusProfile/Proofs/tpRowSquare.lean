module
public import Parisi.TorusProfile.Statements.Rows

namespace Parisi.TorusProfile.Proofs

private theorem torusK_sq_eq (d : Dim) (L : Side) (x y : Torus d L) :
    torusK d L x y ^ 2 = (2 * (d.val : ℝ))⁻¹ * torusK d L x y := by
  unfold torusK
  split_ifs <;> ring

public theorem tpRowSquare : Parisi.tpRowSquareStatement := by
  unfold Parisi.tpRowSquareStatement
  intro d L x hmass
  have hsum : ∑ y, torusK d L x y ^ 2 = (2 * (d.val : ℝ))⁻¹ * ∑ y, torusK d L x y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => torusK_sq_eq d L x y
  rw [hsum, hmass, mul_one, one_div]

end Parisi.TorusProfile.Proofs

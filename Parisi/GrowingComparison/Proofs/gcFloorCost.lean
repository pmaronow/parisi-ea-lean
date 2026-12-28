module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

private theorem floor_core (x K : ℝ) (m : ℕ) (hx : 24 ≤ x) (hK : K ≤ x) (hm : 4 ≤ m) :
    (16 * K + 8) * (x ^ (-(m : ℝ))) ^ 2 ≤ x ^ (-(m : ℝ)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hf : 0 < x ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hx0 _

  have hsq : 16 * K + 8 ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith [mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ x - 24)]

  have hexp : x ^ (2 : ℝ) * x ^ (-(m : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hx1
    have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith

  have hmul : (16 * K + 8) * x ^ (-(m : ℝ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hsq hf.le) hexp
  rw [sq]
  calc (16 * K + 8) * (x ^ (-(m : ℝ)) * x ^ (-(m : ℝ)))
      = ((16 * K + 8) * x ^ (-(m : ℝ))) * x ^ (-(m : ℝ)) := by ring
    _ ≤ x ^ (-(m : ℝ)) := mul_le_of_le_one_left hf.le hmul

public theorem gcFloorCost : Parisi.gcFloorCostStatement := by
  unfold Parisi.gcFloorCostStatement
  intro d m K hd hm hK
  unfold Parisi.gcFloor
  exact floor_core (d.val : ℝ) K m hd hK hm

end Parisi.GrowingComparison.Proofs

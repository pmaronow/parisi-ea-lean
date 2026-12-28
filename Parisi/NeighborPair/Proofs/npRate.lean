module
public import Parisi.NeighborPair.Statements.Counting

namespace Parisi.NeighborPair.Proofs

public theorem npRate : Parisi.npRateStatement := by
  intro D C q hD hq
  have hD0 : 0 < D := by linarith
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  have h1 : 1 ≤ Real.sqrt D := by
    have h := Real.sqrt_le_sqrt hD
    rwa [Real.sqrt_one] at h
  have hsD : Real.sqrt D ≤ D := by nlinarith
  have h2 : 2 * q ≤ 3 / D := by
    have h := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)
    have e : 2 * (3 / (2 * D)) = 3 / D := by ring
    linarith
  have h3 : 3 / D ≤ 3 / Real.sqrt D :=
    div_le_div_of_nonneg_left (by norm_num) hs hsD
  have h4 : (2 * C + 3) / Real.sqrt D
      = C / Real.sqrt D + C / Real.sqrt D + 3 / Real.sqrt D := by ring
  linarith

end Parisi.NeighborPair.Proofs

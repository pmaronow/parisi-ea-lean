module
public import Parisi.ScheduleBounds.Statements.Schedule

namespace Parisi.ScheduleBounds.Proofs

private lemma sbPin_rpow_mul_eight (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow x (1/20 : ℝ) * (Real.rpow x (1/20 : ℝ)) ^ 8 = Real.rpow x (9/20 : ℝ) := by
  have h9 : (x ^ (1/20 : ℝ)) ^ (9 : ℕ) = x ^ (9/20 : ℝ) := by
    rw [← Real.rpow_natCast (x ^ (1/20 : ℝ)) 9, ← Real.rpow_mul hx]
    norm_num
  change x ^ (1/20 : ℝ) * (x ^ (1/20 : ℝ)) ^ 8 = x ^ (9/20 : ℝ)
  rw [← h9]
  ring

public theorem sbPinPower : Parisi.sbPinPowerStatement := by
  intro x C A m hx hm hC
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hy0 : (0:ℝ) ≤ Real.rpow x (1/20 : ℝ) := Real.rpow_nonneg hx0 _
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have hm8 : (m:ℝ)^8 ≤ (C * Real.rpow x (1/20 : ℝ))^8 := pow_le_pow_left₀ hm0 hm 8
  have hy8 : (0:ℝ) ≤ (Real.rpow x (1/20 : ℝ))^8 := pow_nonneg hy0 8
  have hA : (0:ℝ) ≤ 8 * (A:ℝ)^2 := by positivity
  push_cast
  calc 8 * (A:ℝ)^2 * (m:ℝ)^8
      ≤ 8 * (A:ℝ)^2 * (C * Real.rpow x (1/20 : ℝ))^8 := mul_le_mul_of_nonneg_left hm8 hA
    _ = (8 * (A:ℝ)^2 * C^8) * (Real.rpow x (1/20 : ℝ))^8 := by ring
    _ ≤ Real.rpow x (1/20 : ℝ) * (Real.rpow x (1/20 : ℝ))^8 :=
        mul_le_mul_of_nonneg_right hC hy8
    _ = Real.rpow x (9/20 : ℝ) := sbPin_rpow_mul_eight x hx0

end Parisi.ScheduleBounds.Proofs

module
public import Parisi.ScheduleBounds.Statements.Schedule

namespace Parisi.ScheduleBounds.Proofs

private lemma rpow_twentieth_pow (x : ℝ) (hx : 0 ≤ x) :
    (Real.rpow x (1/20:ℝ)) ^ 20 = x := by
  change (x ^ (1/20:ℝ)) ^ (20:ℕ) = x
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private lemma mul_rpow_twentieth_pow (C x : ℝ) (hx : 0 ≤ x) :
    (C * Real.rpow x (1/20:ℝ)) ^ 20 = C ^ 20 * x := by
  rw [mul_pow, rpow_twentieth_pow x hx]

public theorem sbOrderPower : Parisi.sbOrderPowerStatement := by
  intro x C A m hx1 hm hCA
  have hx : (0 : ℝ) ≤ x := le_trans zero_le_one hx1
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpow : (m : ℝ) ^ 20 ≤ (C * Real.rpow x (1/20:ℝ)) ^ 20 :=
    pow_le_pow_left₀ hm0 hm 20
  rw [mul_rpow_twentieth_pow C x hx] at hpow
  exact le_trans hpow (mul_le_mul_of_nonneg_right hCA hx)

end Parisi.ScheduleBounds.Proofs

module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

public theorem MbSquareRoot : Parisi.MbSquareRootStatement := by
  intro d L m v f B hm hB hv hf
  have hD : (0:ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos

  have hR0 : 0 ≤ (d.val : ℝ) ^ ((-1:ℝ)/2) := Real.rpow_nonneg hD.le _
  have hR2 : ((d.val : ℝ) ^ ((-1:ℝ)/2)) ^ 2 = 1 / (d.val : ℝ) := by
    have h : ((-1:ℝ)/2) + ((-1:ℝ)/2) = -1 := by norm_num
    rw [sq, ← Real.rpow_add hD, h, Real.rpow_neg_one, one_div]

  have hsq : ∀ y, f y ^ 2 ≤ ((32:ℝ)^m * B)^2 * v y ^ 2 := by
    intro y
    have h2 := pow_le_pow_left₀ (abs_nonneg (f y)) (hf y) 2
    rw [sq_abs, mul_pow, sq_abs] at h2
    exact h2

  have hS1 : ∑ y, f y ^ 2 ≤ ((32:ℝ)^m * B)^2 * ∑ y, v y ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun y _ => hsq y)
  have hS2 : ∑ y, f y ^ 2 ≤ ((32:ℝ)^m * B)^2 * (16 / (d.val : ℝ)) :=
    le_trans hS1 (mul_le_mul_of_nonneg_left hv (sq_nonneg _))

  have hkey : ((32:ℝ)^m * B)^2 * (16 / (d.val : ℝ))
      ≤ (4 * (32:ℝ)^m * B * (d.val : ℝ) ^ ((-1:ℝ)/2))^2 := by
    have e : (4 * (32:ℝ)^m * B * (d.val : ℝ) ^ ((-1:ℝ)/2))^2
        = ((32:ℝ)^m * B)^2 * (16 * ((d.val : ℝ) ^ ((-1:ℝ)/2)) ^ 2) := by ring
    rw [e, hR2]
    apply le_of_eq
    ring

  have h4 : (4:ℝ) * 32^m ≤ 128^m := by
    have e : (128:ℝ)^m = 4^m * 32^m := by
      rw [← mul_pow]; norm_num
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (4:ℝ) = 4^1 := by norm_num
      _ ≤ 4^m := pow_le_pow_right₀ (by norm_num) (by omega)
  have hY : 0 ≤ 4 * (32:ℝ)^m * B * (d.val : ℝ) ^ ((-1:ℝ)/2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hB) hR0
  have hmain : 4 * (32:ℝ)^m * B * (d.val : ℝ) ^ ((-1:ℝ)/2)
      ≤ (128:ℝ)^m * (d.val : ℝ) ^ ((-1:ℝ)/2) * B := by
    calc 4 * (32:ℝ)^m * B * (d.val : ℝ) ^ ((-1:ℝ)/2)
        = (4 * (32:ℝ)^m) * (B * (d.val : ℝ) ^ ((-1:ℝ)/2)) := by ring
      _ ≤ (128:ℝ)^m * (B * (d.val : ℝ) ^ ((-1:ℝ)/2)) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg hB hR0)
      _ = (128:ℝ)^m * (d.val : ℝ) ^ ((-1:ℝ)/2) * B := by ring
  have hsq2 := pow_le_pow_left₀ hY hmain 2
  have hpos : 0 ≤ (128:ℝ)^m * (d.val : ℝ) ^ ((-1:ℝ)/2) * B := le_trans hY hmain
  calc Real.sqrt (∑ y, f y ^ 2)
      ≤ Real.sqrt (((128:ℝ)^m * (d.val : ℝ) ^ ((-1:ℝ)/2) * B)^2) :=
        Real.sqrt_le_sqrt (le_trans hS2 (le_trans hkey hsq2))
    _ = (128:ℝ)^m * (d.val : ℝ) ^ ((-1:ℝ)/2) * B := Real.sqrt_sq hpos

end Parisi.MomentBound.Proofs

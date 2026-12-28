module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

private lemma rpow_neg_natCast_eq (x : ℝ) (hx : 0 < x) (q : ℝ) (N : ℕ) (h : q = (N:ℝ)) :
    Real.rpow x (-q) = (x ^ N)⁻¹ := by
  rw [h]
  show x ^ (-(N:ℝ)) = (x ^ N)⁻¹
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma psDOrder_eq_nat (n j : ℕ) (hn : 1 ≤ n) :
    Parisi.psDOrder n j = (((n - 1) + 2 * j + 2 : ℕ) : ℝ) := by
  unfold Parisi.psDOrder
  congr 1
  omega

private lemma cancel_key (y : ℝ) (hy : 0 < y) (n j : ℕ) :
    y ^ (n - 1) * y ^ (2 * j) * (y ^ ((n - 1) + 2 * j + 2))⁻¹ = 1 / y ^ 2 := by
  have hp : y ^ (n - 1) * y ^ (2 * j) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hy.ne') (pow_ne_zero _ hy.ne')
  rw [pow_add, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp, one_mul, one_div]

public theorem PsDCancel : Parisi.PsDCancelStatement := by
  unfold Parisi.PsDCancelStatement
  intro C b n j k hn
  have hpos : (0:ℝ) < 1 + (k:ℝ) := by positivity
  have hR := rpow_neg_natCast_eq (1 + (k:ℝ)) hpos (Parisi.psDOrder n j) ((n - 1) + 2 * j + 2)
    (psDOrder_eq_nat n j hn)
  have key := cancel_key (1 + (k:ℝ)) hpos n j
  unfold Parisi.Spatial.tailCost
  simp only [Nat.cast_zero, add_zero]
  have hOne : Real.rpow 1 (-Parisi.psDOrder n j) = 1 := Real.one_rpow _
  rw [hR, hOne]
  linear_combination
    (Real.rpow (C * Parisi.psDOrder n j) (Parisi.psDOrder n j) *
      Parisi.Spatial.pinCost C b n (Parisi.psDOrder n j)) * key

end Parisi.PinSeries.Proofs

module
public import Parisi.SingleTransfer.Statements.Comparison

namespace Parisi.SingleTransfer.Proofs

private theorem sqrt_product_eq (N k r A : ℝ) (hN : 0 < N) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hA : 0 ≤ A) :
    Real.sqrt (N * r * A) * Real.sqrt (N * k) =
      N * (Real.sqrt k * Real.sqrt r * Real.sqrt A) := by
  have hNrA : 0 ≤ N * r * A := mul_nonneg (mul_nonneg hN.le hr) hA
  rw [← Real.sqrt_mul hNrA]
  have hk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk
  have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  have hA2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hsq : N * r * A * (N * k) = (N * (Real.sqrt k * Real.sqrt r * Real.sqrt A)) ^ 2 := by
    linear_combination (-N ^ 2 * Real.sqrt r ^ 2 * Real.sqrt A ^ 2) * hk2
      + (-N ^ 2 * k * Real.sqrt A ^ 2) * hr2 + (-N ^ 2 * k * r) * hA2
  rw [hsq, Real.sqrt_sq (mul_nonneg hN.le (by positivity))]

public theorem StCancel : Parisi.StCancelStatement := by
  unfold Parisi.StCancelStatement
  intro N k r A x y hN hk hr hA h
  rw [sqrt_product_eq N k r A hN hk hr hA] at h
  have hL : |N * x - N * y| = N * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos hN]
  rw [hL] at h
  exact le_of_mul_le_mul_left h hN

end Parisi.SingleTransfer.Proofs

module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

theorem sqrt_sq_mul_le_aux (r t B : ℝ) (hr : 0 < r) (hrt : r ≤ t) :
    Real.sqrt (r ^ 2 * B) ≤ t * Real.sqrt B := by
  rcases le_total 0 B with hB | hB
  · rw [Real.sqrt_mul (sq_nonneg r) B, Real.sqrt_sq hr.le]
    exact mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg B)
  · have h1 : r ^ 2 * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hB
    simp [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos hB]

public theorem StSmRoot : Parisi.StSmRootStatement := by
  intro θ A B hpos hle hA
  subst hA
  exact sqrt_sq_mul_le_aux _ _ B hpos hle

end Parisi.SingleTransfer.Proofs

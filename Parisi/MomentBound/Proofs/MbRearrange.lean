module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

public theorem MbRearrange : Parisi.MbRearrangeStatement := by
  unfold Parisi.MbRearrangeStatement
  intro M X t A H R η hM ht hη hR1 hRA hAH hAη h1 h2 h3
  have hA0 : 0 ≤ A := by linarith
  have hAη0 : 0 ≤ A * η := mul_nonneg hA0 hη
  have hη8 : A * η ≤ 1/8 := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 ≤ H * t := mul_nonneg (by linarith) ht

  have k1 : A * η * ((2*t + Real.sqrt M) * Real.sqrt M) ≤ A * η * (2*M + t) :=
    mul_le_mul_of_nonneg_left h3 hAη0

  have k2 : 2 * (A * η) * M ≤ 1/4 * M :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  have k3 : (A * η) * t ≤ 1/8 * t := mul_le_mul_of_nonneg_right hη8 ht

  have k4 : A * t ≤ H * t := mul_le_mul_of_nonneg_right hAH ht
  have k5 : R * t ≤ H * t := mul_le_mul_of_nonneg_right (le_trans hRA hAH) ht
  have k6 : 1 * t ≤ H * t := mul_le_mul_of_nonneg_right hH1 ht
  linarith [h1, h2, k1, k2, k3, k4, k5, k6, hH0, ht, hM]

end Parisi.MomentBound.Proofs

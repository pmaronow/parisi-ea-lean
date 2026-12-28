module
public import Parisi.CavityEvaluation.Statements.Sample

namespace Parisi.CavityEvaluation.Proofs

public theorem ceYoung : Parisi.ceYoungStatement := by
  intro r d u a B b hB hb
  have hsq : r ^ 2 * d ^ 2 = (r * |d|) ^ 2 := by
    rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (r * |d| - u⁻¹), sq_nonneg (r * |d| - a⁻¹), hsq, hB, hb]

end Parisi.CavityEvaluation.Proofs

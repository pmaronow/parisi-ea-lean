module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

public theorem MbMainTerm : Parisi.MbMainTermStatement := by
  intro d m M A hA hpow hyoung hbig

  have key : (8 * A * (1 / (d.val : ℝ))) ^ m = (8 * A) ^ m * Parisi.mbFloor d m := by
    rw [mul_pow, hpow]
  have hbig' : 8 * A * (1 / (d.val : ℝ)) * Real.rpow M (1 - 1 / (m : ℝ))
      ≤ M + (8 * A) ^ m * Parisi.mbFloor d m := by
    rw [← key]
    exact hbig

  have hyA : A * ((1 / (d.val : ℝ)) * (1 / (d.val : ℝ)) ^ (2 * m - 2))
      ≤ A * Parisi.mbFloor d m :=
    mul_le_mul_of_nonneg_left hyoung hA
  unfold Parisi.mbLoss

  have eq1 : A * ((1 / (d.val : ℝ)) * (Real.rpow M (1 - 1 / (m : ℝ))
        + (1 / (d.val : ℝ)) ^ (2 * m - 2)))
      = A * (1 / (d.val : ℝ)) * Real.rpow M (1 - 1 / (m : ℝ))
        + A * ((1 / (d.val : ℝ)) * (1 / (d.val : ℝ)) ^ (2 * m - 2)) := by
    ring
  have eq2 : M / 8 + ((8 * A) ^ m / 8 + A) * Parisi.mbFloor d m
      = M / 8 + (8 * A) ^ m * Parisi.mbFloor d m / 8 + A * Parisi.mbFloor d m := by
    ring
  rw [eq1, eq2]

  have hfirst : A * (1 / (d.val : ℝ)) * Real.rpow M (1 - 1 / (m : ℝ))
      ≤ M / 8 + (8 * A) ^ m * Parisi.mbFloor d m / 8 := by
    have h8 : A * (1 / (d.val : ℝ)) * Real.rpow M (1 - 1 / (m : ℝ))
        = (8 * A * (1 / (d.val : ℝ)) * Real.rpow M (1 - 1 / (m : ℝ))) / 8 := by
      ring
    rw [h8]
    linarith
  linarith

end Parisi.MomentBound.Proofs

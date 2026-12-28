module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

open Parisi Parisi.Spatial

public theorem SRScoreWeight : Parisi.SRScoreWeightStatement := by
  intro d L H n j x s U q t B hq ht hsum
  have hpow : 0 ≤ t ^ j := pow_nonneg ht j
  have hword : ∀ z : SRTuple d L H,
      sRScoreWord n j x s U (sRFill z) =
        U (sRFill z) * ∏ r ∈ Finset.range j, score (n+2*r) x s (sRFill z) :=
    fun z => rfl
  calc |t ^ j * ∑ z, q z * sRScoreWord n j x s U (sRFill z)|
      = t ^ j * |∑ z, q z * (U (sRFill z) * ∏ r ∈ Finset.range j, score (n+2*r) x s (sRFill z))| := by
        simp only [hword, abs_mul, abs_of_nonneg hpow]
    _ ≤ t ^ j * ∑ z, |q z * (U (sRFill z) * ∏ r ∈ Finset.range j, score (n+2*r) x s (sRFill z))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpow
    _ = t ^ j * ∑ z, q z * |U (sRFill z)| * ∏ r ∈ Finset.range j, |score (n+2*r) x s (sRFill z)| := by
        congr 1
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [abs_mul, abs_of_nonneg (hq z), abs_mul, Finset.abs_prod]
        ring
    _ ≤ t ^ j * ((6 * (H:ℝ)^2)^j * B) := mul_le_mul_of_nonneg_left hsum hpow
    _ = (6 * t * (H:ℝ)^2)^j * B := by
        rw [show (6 * t * (H:ℝ)^2) = t * (6 * (H:ℝ)^2) by ring, mul_pow]
        ring

end Parisi.SwapRemainder.Proofs

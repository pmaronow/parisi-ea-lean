module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

open Parisi

private lemma psDC_bin_nonneg (n k : ℕ) : 0 ≤ Parisi.Spatial.bin n k := by
  unfold Parisi.Spatial.bin
  exact Nat.cast_nonneg _

private lemma psDC_order_nonneg (n j : ℕ) : 0 ≤ Parisi.psDOrder n j := by
  unfold Parisi.psDOrder
  exact Nat.cast_nonneg _

private lemma psDC_growth_nonneg (n j : ℕ) : 0 ≤ Parisi.psDGrowth n j := by
  unfold Parisi.psDGrowth
  positivity

private lemma psDC_tail_nonneg (C : ℝ) (b n k : ℕ) (q : ℝ) (hC : 1 ≤ C) (hq : 0 ≤ q) :
    0 ≤ Parisi.Spatial.tailCost C b n k q := by
  unfold Parisi.Spatial.tailCost Parisi.Spatial.pinCost
  have h1 : 0 ≤ C * q := mul_nonneg (by linarith) hq
  have h2 : 0 ≤ Real.rpow (C * q) q := Real.rpow_nonneg h1 q
  have h3 : 0 ≤ Real.exp (C * (b:ℝ) * ((n:ℝ) + q + 1) ^ 2) := (Real.exp_pos _).le
  have h4 : 0 ≤ Real.rpow (1 + (k:ℝ)) (-q) := Real.rpow_nonneg (by positivity) _
  exact mul_nonneg (mul_nonneg h2 h3) h4

public theorem PsDCombine : Parisi.PsDCombineStatement := by
  intro C t M b n j k hC ht hM hPoly y z w hy hz hw
  have hB : 0 ≤ Parisi.Spatial.bin n k := psDC_bin_nonneg n k
  have hG : 0 ≤ Parisi.psDGrowth (n+k) j := psDC_growth_nonneg (n+k) j
  have hW : 0 ≤ Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j) :=
    psDC_tail_nonneg C b n k _ hC (psDC_order_nonneg n j)
  have hP : 0 ≤ t ^ j := pow_nonneg ht.le j
  have hPM : 0 ≤ t ^ j * M := mul_nonneg hP hM

  have hzWM : z ≤ Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j) * M :=
    le_trans hz (mul_le_mul_of_nonneg_left hw hW)

  have h1 : Parisi.Spatial.bin n k * |y|
      ≤ Parisi.Spatial.bin n k * (t ^ j * (Parisi.psDGrowth (n+k) j *
          (Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j) * M))) := by
    apply mul_le_mul_of_nonneg_left _ hB
    exact le_trans hy (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hzWM hG) hP)

  have h2 : Parisi.Spatial.bin n k * (t ^ j * (Parisi.psDGrowth (n+k) j *
          (Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j) * M)))
      = (t ^ j * M) * (Parisi.Spatial.bin n k * Parisi.psDGrowth (n+k) j *
          Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j)) := by
    ring

  have h3 := mul_le_mul_of_nonneg_left hPoly hPM
  have h4 : (t ^ j * M) * ((Parisi.psDGrowth n j *
          Parisi.Spatial.tailCost C b n 0 (Parisi.psDOrder n j)) * (1 / (1 + (k:ℝ))^2))
      = (t ^ j * M * (Parisi.psDGrowth n j *
          Parisi.Spatial.tailCost C b n 0 (Parisi.psDOrder n j))) * (1 / (1 + (k:ℝ))^2) := by
    ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB]
  exact h1.trans (h2.le.trans (h3.trans h4.le))

end Parisi.PinSeries.Proofs

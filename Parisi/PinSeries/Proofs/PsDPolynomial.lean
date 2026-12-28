module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Spatial

private theorem psD_order_nonneg (n j : ℕ) : 0 ≤ Parisi.psDOrder n j := by
  unfold Parisi.psDOrder
  positivity

private theorem psD_growth_nonneg (n j : ℕ) : 0 ≤ Parisi.psDGrowth n j := by
  unfold Parisi.psDGrowth
  positivity

private theorem psD_tail_nonneg (C : ℝ) (b n k j : ℕ) (hC : 1 ≤ C) :
    0 ≤ Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j) := by
  have hq := psD_order_nonneg n j
  have hCq : 0 ≤ C * Parisi.psDOrder n j := mul_nonneg (by linarith) hq
  unfold Parisi.Spatial.tailCost
  apply mul_nonneg
  · apply mul_nonneg
    · exact Real.rpow_nonneg hCq _
    · unfold Parisi.Spatial.pinCost
      positivity
  · exact Real.rpow_nonneg (by positivity) _

private theorem psD_growth_shift (n k j : ℕ) (hn : 1 ≤ n) :
    Parisi.psDGrowth (n+k) j ≤ Parisi.psDGrowth n j * (1 + (k:ℝ))^(2*j) := by
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  have hbase : ((n+k : ℕ):ℝ) + 2*(j:ℝ) ≤ ((n:ℝ) + 2*(j:ℝ)) * (1 + (k:ℝ)) := by
    push_cast
    nlinarith [mul_nonneg hk (sub_nonneg.2 hn'), mul_nonneg hk hj]
  have hpos : (0:ℝ) ≤ ((n+k : ℕ):ℝ) + 2*(j:ℝ) := by positivity
  have hpow := pow_le_pow_left₀ hpos hbase (2*j)
  rw [mul_pow] at hpow
  unfold Parisi.psDGrowth
  calc (8:ℝ)^j * (((n+k : ℕ):ℝ) + 2*(j:ℝ))^(2*j)
      ≤ (8:ℝ)^j * (((n:ℝ) + 2*(j:ℝ))^(2*j) * (1 + (k:ℝ))^(2*j)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (8:ℝ)^j * ((n:ℝ) + 2*(j:ℝ))^(2*j) * (1 + (k:ℝ))^(2*j) := by ring

public theorem PsDPolynomial : Parisi.PsDPolynomialStatement := by
  unfold Parisi.PsDPolynomialStatement
  intro hcancel hbin C b n j k hC hn
  have hB : Parisi.Spatial.bin n k ≤ (1 + (k:ℝ))^(n-1) := hbin n k hn
  have hG := psD_growth_shift n k j hn
  have hT := psD_tail_nonneg C b n k j hC
  have hGn := psD_growth_nonneg (n+k) j
  have h1 : Parisi.Spatial.bin n k * Parisi.psDGrowth (n+k) j ≤
      (1 + (k:ℝ))^(n-1) * (Parisi.psDGrowth n j * (1 + (k:ℝ))^(2*j)) :=
    mul_le_mul hB hG hGn (pow_nonneg (by positivity) _)
  have h2 := mul_le_mul_of_nonneg_right h1 hT
  have hc := hcancel C b n j k hn
  calc Parisi.Spatial.bin n k * Parisi.psDGrowth (n+k) j *
        Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j)
      ≤ (1 + (k:ℝ))^(n-1) * (Parisi.psDGrowth n j * (1 + (k:ℝ))^(2*j)) *
        Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j) := h2
    _ = Parisi.psDGrowth n j * ((1 + (k:ℝ))^(n-1) * (1 + (k:ℝ))^(2*j) *
        Parisi.Spatial.tailCost C b n k (Parisi.psDOrder n j)) := by ring
    _ = Parisi.psDGrowth n j * (Parisi.Spatial.tailCost C b n 0 (Parisi.psDOrder n j) *
        (1 / (1 + (k:ℝ))^2)) := by rw [hc]
    _ = (Parisi.psDGrowth n j * Parisi.Spatial.tailCost C b n 0 (Parisi.psDOrder n j)) *
        (1 / (1 + (k:ℝ))^2) := by ring

end Parisi.PinSeries.Proofs

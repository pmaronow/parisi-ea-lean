module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Spatial

private lemma psGUpperCost_exponent (C : ℝ) (A m b n : ℕ) (hC : 1 ≤ C)
    (hA : 1 ≤ A) (hm : 4 ≤ m) (hn : 1 ≤ n) (hnA : n ≤ A * m ^ 4)
    (hbA : b ≤ A * m ^ 8) :
    C * (b:ℝ) * ((n:ℝ) + (n:ℝ) + 1) ^ 2 ≤ 9 * C * (A:ℝ) ^ 3 * (m:ℝ) ^ 19 := by
  have hC0 : (0:ℝ) ≤ C := by linarith
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by
    have : (1:ℕ) ≤ m := by omega
    exact_mod_cast this
  have hnR : (n:ℝ) ≤ (A:ℝ) * (m:ℝ) ^ 4 := by exact_mod_cast hnA
  have hbR : (b:ℝ) ≤ (A:ℝ) * (m:ℝ) ^ 8 := by exact_mod_cast hbA
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    have : (1:ℕ) ≤ n := hn
    exact_mod_cast this
  have hb0 : (0:ℝ) ≤ (b:ℝ) := by positivity
  have hS0 : (0:ℝ) ≤ (n:ℝ) + (n:ℝ) + 1 := by positivity
  have hS3 : (n:ℝ) + (n:ℝ) + 1 ≤ 3 * ((A:ℝ) * (m:ℝ) ^ 4) := by linarith
  have hSsq : ((n:ℝ) + (n:ℝ) + 1) ^ 2 ≤ (3 * ((A:ℝ) * (m:ℝ) ^ 4)) ^ 2 :=
    pow_le_pow_left₀ hS0 hS3 2
  calc C * (b:ℝ) * ((n:ℝ) + (n:ℝ) + 1) ^ 2
      ≤ C * ((A:ℝ) * (m:ℝ) ^ 8) * ((n:ℝ) + (n:ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbR hC0) (by positivity)
    _ ≤ C * ((A:ℝ) * (m:ℝ) ^ 8) * (3 * ((A:ℝ) * (m:ℝ) ^ 4)) ^ 2 :=
        mul_le_mul_of_nonneg_left hSsq (by positivity)
    _ = 9 * C * (A:ℝ) ^ 3 * (m:ℝ) ^ 16 := by ring
    _ ≤ 9 * C * (A:ℝ) ^ 3 * (m:ℝ) ^ 19 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by norm_num)) (by positivity)

public theorem PsGUpperCost : Parisi.PsGUpperCostStatement := by
  intro C d A m b n hC hreg
  unfold regime at hreg
  obtain ⟨hA, hm, hn, _, hnA, hbA⟩ := hreg
  unfold pinCost
  exact Real.exp_le_exp.mpr (psGUpperCost_exponent C A m b n hC hA hm hn hnA hbA)

end Parisi.PinSeries.Proofs

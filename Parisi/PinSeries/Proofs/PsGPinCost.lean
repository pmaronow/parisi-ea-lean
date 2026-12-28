module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Spatial

public theorem PsGPinCost : Parisi.PsGPinCostStatement := by
  intro C d A m b n hC hreg
  dsimp only
  unfold Parisi.Spatial.regime at hreg
  obtain ⟨hA, hm, hn, -, hnA, hbA⟩ := hreg
  have hC0 : (0:ℝ) ≤ C := by linarith
  have hA' : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by linarith
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hnA' : (n:ℝ) ≤ (A:ℝ) * (m:ℝ)^4 := by exact_mod_cast hnA
  have hbA' : (b:ℝ) ≤ (A:ℝ) * (m:ℝ)^8 := by exact_mod_cast hbA
  have hm4 : (m:ℝ)^4 ≤ (m:ℝ)^6 := pow_le_pow_right₀ hm1 (by norm_num)
  have hnA6 : (n:ℝ) ≤ (A:ℝ) * (m:ℝ)^6 :=
    le_trans hnA' (mul_le_mul_of_nonneg_left hm4 (by linarith))
  have hm6 : (1:ℝ) ≤ (m:ℝ)^6 := one_le_pow₀ hm1
  have hAm6 : (1:ℝ) ≤ (A:ℝ) * (m:ℝ)^6 := by nlinarith
  have hsum : (n:ℝ) + 100 * (A:ℝ) * (m:ℝ)^6 + 1 ≤ 102 * ((A:ℝ) * (m:ℝ)^6) := by
    linarith
  have hq0 : (0:ℝ) ≤ (n:ℝ) + 100 * (A:ℝ) * (m:ℝ)^6 + 1 := by positivity
  have hsq : ((n:ℝ) + 100 * (A:ℝ) * (m:ℝ)^6 + 1)^2
      ≤ (102 * ((A:ℝ) * (m:ℝ)^6))^2 := pow_le_pow_left₀ hq0 hsum 2
  have hbound1 : C * (b:ℝ) * ((n:ℝ) + 100 * (A:ℝ) * (m:ℝ)^6 + 1)^2
      ≤ C * ((A:ℝ) * (m:ℝ)^8) * (102 * ((A:ℝ) * (m:ℝ)^6))^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hbA' hC0) hsq (sq_nonneg _)
      (mul_nonneg hC0 (by positivity))
  have hm2 : (0:ℝ) < (m:ℝ)^2 := pow_pos (by linarith) 2
  have hp : (m:ℝ)^20 ≤ (m:ℝ)^19 * (m:ℝ)^2 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hm1 (by norm_num)
  have hK : (0:ℝ) ≤ 102^2 * C * (A:ℝ)^3 :=
    mul_nonneg (mul_nonneg (by norm_num) hC0) (by positivity)
  rw [div_le_iff₀ hm2]
  calc C * (b:ℝ) * ((n:ℝ) + 100 * (A:ℝ) * (m:ℝ)^6 + 1)^2
      ≤ C * ((A:ℝ) * (m:ℝ)^8) * (102 * ((A:ℝ) * (m:ℝ)^6))^2 := hbound1
    _ = 102^2 * C * (A:ℝ)^3 * (m:ℝ)^20 := by ring
    _ ≤ 102^2 * C * (A:ℝ)^3 * ((m:ℝ)^19 * (m:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hp hK
    _ = 102^2 * C * (A:ℝ)^3 * (m:ℝ)^19 * (m:ℝ)^2 := by ring

end Parisi.PinSeries.Proofs

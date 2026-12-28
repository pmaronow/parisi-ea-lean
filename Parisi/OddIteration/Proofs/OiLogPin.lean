module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

private lemma oiLogPin_log_size (A m b n v : ℕ) (hA : 1 ≤ A) (hm : 4 ≤ m) (hn : 1 ≤ n)
    (hnle : n ≤ A*m^4) (hvle : v ≤ A*m^4) (hble : b ≤ A*m^8) :
    Real.log ((n:ℝ)+v+b) ≤ 3*(A:ℝ) + 8*(m:ℝ) := by
  have hAr : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hA0pos : (0:ℝ) < A := by linarith
  have hA0 : (A:ℝ) ≠ 0 := hA0pos.ne'
  have hmr : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hm1 : (1:ℝ) ≤ m := by linarith
  have hm4 : (m:ℝ)^4 ≤ (m:ℝ)^8 := pow_le_pow_right₀ hm1 (by norm_num)
  have hnR : (n:ℝ) ≤ (A:ℝ)*(m:ℝ)^4 := by exact_mod_cast hnle
  have hvR : (v:ℝ) ≤ (A:ℝ)*(m:ℝ)^4 := by exact_mod_cast hvle
  have hbR : (b:ℝ) ≤ (A:ℝ)*(m:ℝ)^8 := by exact_mod_cast hble
  have hnpos : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hvpos : (0:ℝ) ≤ v := Nat.cast_nonneg v
  have hbpos : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : (A:ℝ)*(m:ℝ)^4 ≤ (A:ℝ)*(m:ℝ)^8 :=
    mul_le_mul_of_nonneg_left hm4 (by linarith)
  have hsum_le : (n:ℝ)+v+b ≤ 3*(A:ℝ)*(m:ℝ)^8 := by
    have e : 3*(A:ℝ)*(m:ℝ)^8 = 3*((A:ℝ)*(m:ℝ)^8) := by ring
    rw [e]
    linarith
  have hsum_pos : (0:ℝ) < (n:ℝ)+v+b := by linarith
  have hm8 : (m:ℝ)^8 ≠ 0 := (pow_pos hm0 8).ne'
  have h3A : 3*(A:ℝ) ≠ 0 := by positivity
  have hlog1 : Real.log ((n:ℝ)+v+b) ≤ Real.log (3*(A:ℝ)*(m:ℝ)^8) :=
    Real.log_le_log hsum_pos hsum_le
  have hlog2 : Real.log (3*(A:ℝ)*(m:ℝ)^8) = Real.log 3 + Real.log (A:ℝ) + 8 * Real.log (m:ℝ) := by
    rw [Real.log_mul h3A hm8, Real.log_mul (by norm_num) hA0, Real.log_pow]
    norm_num
  have b3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith
  have bA : Real.log (A:ℝ) ≤ (A:ℝ) - 1 := Real.log_le_sub_one_of_pos hA0pos
  have bm : Real.log (m:ℝ) ≤ (m:ℝ) - 1 := Real.log_le_sub_one_of_pos hm0
  linarith

public theorem OiLogPin : Parisi.oiLogPinStatement := by
  unfold Parisi.oiLogPinStatement
  intro d A m b n v R h
  unfold Parisi.Spatial.extended Parisi.Spatial.regime at h
  obtain ⟨⟨hA, hm, hn, hd, hnle, hble⟩, _, hvle, _⟩ := h
  have hAr : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hmr : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hm1 : (1:ℝ) ≤ m := by linarith
  have hnn : (0:ℝ) ≤ 9 + 3*(A:ℝ) := by positivity
  have hlogS := oiLogPin_log_size A m b n v hA hm hn hnle hvle hble
  have hLS : (m:ℝ)^3 * Real.log ((n:ℝ)+v+b) ≤ (m:ℝ)^3 * (3*(A:ℝ) + 8*(m:ℝ)) :=
    mul_le_mul_of_nonneg_left hlogS (by positivity)
  have hm3 : (m:ℝ)^3 ≤ (m:ℝ)^4 := pow_le_pow_right₀ hm1 (by norm_num)
  have h3A : 3*(A:ℝ)*(m:ℝ)^3 ≤ 3*(A:ℝ)*(m:ℝ)^4 :=
    mul_le_mul_of_nonneg_left hm3 (by positivity)
  have ex : (m:ℝ)^3 * (3*(A:ℝ) + 8*(m:ℝ)) = 3*(A:ℝ)*(m:ℝ)^3 + 8*(m:ℝ)^4 := by ring
  have hX : (m:ℝ)^4 + (m:ℝ)^3 * Real.log ((n:ℝ)+v+b) ≤ (9+3*(A:ℝ)) * (m:ℝ)^4 := by
    have e2 : (9+3*(A:ℝ)) * (m:ℝ)^4 = 9*(m:ℝ)^4 + 3*(A:ℝ)*(m:ℝ)^4 := by ring
    rw [e2]
    linarith
  have hfinal_m5 : (m:ℝ)^5 ≤ (A:ℝ) * Real.log (d.val : ℝ) := by
    have : (m:ℝ)^5 ≤ (m:ℝ)^20 := pow_le_pow_right₀ hm1 (by norm_num)
    linarith
  rw [le_div_iff₀ hm0]
  have h1 := mul_le_mul_of_nonneg_right hX hm0.le
  have h2 := mul_le_mul_of_nonneg_left hfinal_m5 hnn
  have e3 : (9+3*(A:ℝ)) * (m:ℝ)^4 * (m:ℝ) = (9+3*(A:ℝ)) * (m:ℝ)^5 := by ring
  have e4 : (9+3*(A:ℝ)) * ((A:ℝ) * Real.log (d.val : ℝ)) = (9+3*(A:ℝ)) * (A:ℝ) * Real.log (d.val : ℝ) := by
    ring
  linarith

end Parisi.OddIteration.Proofs

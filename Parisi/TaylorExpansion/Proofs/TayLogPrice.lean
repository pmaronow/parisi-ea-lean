module
public import Parisi.TaylorExpansion.Statements.Absorption

namespace Parisi.TaylorExpansion.Proofs

private theorem tayLog_poly_bound (C A M : ℝ) (hC : 1 ≤ C) (hA : 1 ≤ A) (hM : 4 ≤ M) :
    A * M ^ 8 + 4 * M * (C + 2 * A * M ^ 4) ≤ A * (1 + 8 * C) * M ^ 19 := by
  have hM0 : 0 ≤ M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hA0 : 0 ≤ A := by linarith
  have h8 : M ^ 8 ≤ M ^ 19 := pow_le_pow_right₀ hM1 (by norm_num)
  have h1 : M ≤ M ^ 5 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 5 := pow_le_pow_right₀ hM1 (by norm_num)
  have h14' : M ≤ M ^ 14 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 14 := pow_le_pow_right₀ hM1 (by norm_num)
  have h14 : 2 ≤ M ^ 14 := by linarith
  have h19 : 2 * M ^ 5 ≤ M ^ 19 := by
    calc 2 * M ^ 5 = M ^ 5 * 2 := by ring
      _ ≤ M ^ 5 * M ^ 14 := mul_le_mul_of_nonneg_left h14 (pow_nonneg hM0 5)
      _ = M ^ 19 := by ring
  have hAC : C ≤ A * C := le_mul_of_one_le_left hC0 hA
  have hAC' : A ≤ A * C := le_mul_of_one_le_right hA0 hC

  have s1 : A * M ^ 8 ≤ A * M ^ 19 := mul_le_mul_of_nonneg_left h8 hA0

  have s2 : M * C ≤ M ^ 5 * (A * C) :=
    le_trans (mul_le_mul_of_nonneg_right h1 hC0) (mul_le_mul_of_nonneg_left hAC (pow_nonneg hM0 5))

  have s3 : A * M ^ 5 ≤ A * C * M ^ 5 :=
    mul_le_mul_of_nonneg_right hAC' (pow_nonneg hM0 5)

  have hACnn : 0 ≤ A * C := mul_nonneg hA0 hC0
  have s4 : A * C * (2 * M ^ 5) ≤ A * C * M ^ 19 := mul_le_mul_of_nonneg_left h19 hACnn
  have s5 : 0 ≤ A * C * M ^ 19 := mul_nonneg hACnn (pow_nonneg hM0 19)
  nlinarith [s1, s2, s3, s4, s5]

public theorem TayLogPrice : Parisi.TayLogPriceStatement := by
  intro C A m b n hC hA hm hb hn hbA hnA
  have hC1 : (1:ℝ) ≤ C := hC
  have hA1 : (1:ℝ) ≤ A := hA
  have hC0 : (0:ℝ) < C := by linarith
  have hA0 : (0:ℝ) ≤ A := by linarith
  have hM : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hM0 : (0:ℝ) ≤ (m:ℝ) := by linarith
  have hM1 : (1:ℝ) ≤ (m:ℝ) := by linarith
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have hnm_pos : (0:ℝ) < (n:ℝ) + (m:ℝ) := by linarith
  have hm4 : (m:ℝ) ≤ (m:ℝ) ^ 4 := by
    calc (m:ℝ) = (m:ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (m:ℝ) ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
  have hm4A : (m:ℝ) ^ 4 ≤ A * (m:ℝ) ^ 4 := le_mul_of_one_le_left (by positivity) hA1
  have hnm_le : (n:ℝ) + (m:ℝ) ≤ 2 * (A * (m:ℝ) ^ 4) := by linarith
  have hlb : Real.log (b:ℝ) ≤ A * (m:ℝ) ^ 8 := by
    have := Real.log_le_sub_one_of_pos hb'
    have hb_le : (b:ℝ) ≤ A * (m:ℝ) ^ 8 := hbA
    linarith
  have hlC : Real.log C ≤ C := by
    have := Real.log_le_sub_one_of_pos hC0
    linarith
  have hlnm : Real.log ((n:ℝ) + (m:ℝ)) ≤ 2 * (A * (m:ℝ) ^ 4) := by
    have := Real.log_le_sub_one_of_pos hnm_pos
    linarith
  push_cast
  rw [Real.log_mul hb'.ne' (pow_pos (mul_pos hC0 hnm_pos) _).ne', Real.log_pow,
    Real.log_mul hC0.ne' hnm_pos.ne']
  push_cast
  have key := tayLog_poly_bound C A (m:ℝ) hC1 hA1 hM
  have h4 : (0:ℝ) ≤ 4 * (m:ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hlC hlnm) h4
  nlinarith [hlb, hmul, key]

end Parisi.TaylorExpansion.Proofs

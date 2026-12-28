module
public import Parisi.PinSeries.Statements.Comparison

namespace Parisi.PinSeries.Proofs

private lemma psCost_rpow (b : ℕ) (q : ℝ) :
    Real.rpow (((2:ℝ)^b)⁻¹) (-q) = Real.exp (q * ((b:ℝ) * Real.log 2)) := by
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow]
  congr 1
  ring

private lemma psCost_exp_le (t g b n q : ℝ) (ht : 0 < t) (hg : 0 < g) (hb : 0 ≤ b)
    (hn : 0 ≤ n) (hq : 0 ≤ q) :
    10 * (max n q + 1) ^ 2 * (b * (t + g + 1)) + q * (b * Real.log 2)
      + 10 * (max n 0 + 1) ^ 2 * (b * (t + g + 1))
      ≤ (40 * (t + g + 1) + 1) * b * (n + q + 1) ^ 2 := by
  have hK : 0 ≤ b * (t + g + 1) := mul_nonneg hb (by linarith)
  have hS : 0 ≤ n + q + 1 := by linarith
  have hMq : max n q ≤ n + q := max_le (by linarith) (by linarith)
  have hM0 : max n 0 ≤ n + q := max_le (by linarith) (by linarith)
  have hMq0 : 0 ≤ max n q + 1 := by linarith [le_max_left n q]
  have hM00 : 0 ≤ max n 0 + 1 := by linarith [le_max_left n 0]
  have hsq1 : (max n q + 1) ^ 2 ≤ (n + q + 1) ^ 2 := by nlinarith
  have hsq0 : (max n 0 + 1) ^ 2 ≤ (n + q + 1) ^ 2 := by nlinarith
  have h1 : 10 * (max n q + 1) ^ 2 * (b * (t + g + 1))
      ≤ 10 * (n + q + 1) ^ 2 * (b * (t + g + 1)) :=
    by nlinarith [mul_le_mul_of_nonneg_right hsq1 hK]
  have h2 : 10 * (max n 0 + 1) ^ 2 * (b * (t + g + 1))
      ≤ 10 * (n + q + 1) ^ 2 * (b * (t + g + 1)) :=
    by nlinarith [mul_le_mul_of_nonneg_right hsq0 hK]
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have h4 : b * Real.log 2 ≤ b := by nlinarith
  have h5 : q * (b * Real.log 2) ≤ q * b := mul_le_mul_of_nonneg_left h4 hq
  have hq2 : q ≤ (n + q + 1) ^ 2 := by nlinarith [sq_nonneg (n + q)]
  have h6 : b * q ≤ b * (n + q + 1) ^ 2 := mul_le_mul_of_nonneg_left hq2 hb
  have h7 : 0 ≤ (n + q + 1) ^ 2 * (b * (t + g + 1)) :=
    mul_nonneg (sq_nonneg _) hK
  nlinarith [h1, h2, h5, h6, h7]

public theorem PsCost : Parisi.PsCostStatement := by
  intro p b n q hq
  dsimp only
  have hb : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  rw [psCost_rpow, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Parisi.psFactor, Parisi.psD, Parisi.psC]
  exact psCost_exp_le p.t p.γ (b:ℝ) (n:ℝ) q p.ht p.hγ hb hn hq

end Parisi.PinSeries.Proofs

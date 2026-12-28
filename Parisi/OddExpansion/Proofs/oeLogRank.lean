module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

private lemma oe_rpow_sixth_le (x : ℝ) (hx : 4 ≤ x) : x ^ (1/6 : ℝ) ≤ x := by
  have h1 : (1 : ℝ) ≤ x := by linarith
  calc x ^ (1/6 : ℝ) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = x := Real.rpow_one x

private lemma oe_log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma oe_poly_le (x : ℝ) (hx : 4 ≤ x) : 1 + 2 * (x + 1) * x ≤ x ^ 6 / 2 := by
  have h1 : 1 + 2 * (x + 1) * x ≤ 4 * x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx)]
  have h2 : (8 : ℝ) ≤ x ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hx 4
    norm_num at h
    linarith
  have h3 : x ^ 2 * 8 ≤ x ^ 2 * x ^ 4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
  have e : x ^ 2 * x ^ 4 = x ^ 6 := by ring
  linarith

public theorem oeLogRank : Parisi.oeLogRankStatement := by
  intro x m hx hm
  have hmx : (m : ℝ) ≤ x := le_trans hm (oe_rpow_sixth_le x hx)
  have hl : Real.log 2 ≤ 1 := oe_log_two_le_one
  have hnn : (0 : ℝ) ≤ 2 * x := by linarith
  have hm1 : (m : ℝ) + 1 ≤ x + 1 := by linarith
  have h2 : 2 * ((m : ℝ) + 1) * x ≤ 2 * (x + 1) * x := by
    have h := mul_le_mul_of_nonneg_right hm1 hnn
    linarith
  have hp := oe_poly_le x hx
  linarith

end Parisi.OddExpansion.Proofs

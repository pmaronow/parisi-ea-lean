module
public import Parisi.GrowingComparison.Statements.Scales

namespace Parisi.GrowingComparison.Proofs

private lemma two_sqrt_le (x : ℝ) (hx : 0 ≤ x) : 2 * Real.sqrt x ≤ 1 + x := by
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

private lemma four_sq_le_six (x : ℝ) (hx : 32 ≤ x) : 4 * x ^ 2 ≤ x ^ 6 := by
  have h2 : 1024 ≤ x ^ 2 := by nlinarith
  have h6 : x ^ 6 = x ^ 2 * (x ^ 2) ^ 2 := by ring
  rw [h6]
  nlinarith [mul_le_mul h2 h2 (by norm_num) (by linarith)]

private lemma two_sqrt_le_exp (x : ℝ) (hx : 32 ≤ x) :
    2 * Real.sqrt x ≤ Real.exp (x ^ 6 / 2 - x ^ 2) := by
  have h1 := two_sqrt_le x (by linarith)
  have h6 := four_sq_le_six x hx
  have h7 := Real.add_one_le_exp (x ^ 6 / 2 - x ^ 2)
  nlinarith [sq_nonneg x]

public theorem gcRankExp : Parisi.gcRankExpStatement := by
  intro x t hx ht
  have hx0 : (0 : ℝ) ≤ x := by linarith

  have hR : Real.exp (-x ^ 2) ≤ Real.exp (x * (-t)) ^ 2 := by
    have hsq : Real.exp (x * (-t)) ^ 2
        = Real.exp (x * (-t) + x * (-t)) := by
      rw [Real.exp_add, sq]
    rw [hsq]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left ht hx0]
  have hL : Real.sqrt x * (2 * Real.exp (-x ^ 6 / 2))
      ≤ Real.exp (-x ^ 2) := by
    have hk := two_sqrt_le_exp x hx
    have hfac : Real.exp (x ^ 6 / 2 - x ^ 2) * Real.exp (-x ^ 6 / 2)
        = Real.exp (-x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.sqrt x * (2 * Real.exp (-x ^ 6 / 2))
        = (2 * Real.sqrt x) * Real.exp (-x ^ 6 / 2) := by ring
      _ ≤ Real.exp (x ^ 6 / 2 - x ^ 2) * Real.exp (-x ^ 6 / 2) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = Real.exp (-x ^ 2) := hfac
  exact hL.trans hR

end Parisi.GrowingComparison.Proofs

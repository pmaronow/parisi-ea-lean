module
public import Parisi.Lower.Statements.Blocks

namespace Parisi.Lower.Proofs

private theorem one_le_cosh_aux (h : ℝ) : 1 ≤ Real.cosh h := by
  have ha : 0 < Real.exp h := Real.exp_pos h
  have hab : Real.exp h * Real.exp (-h) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [Real.cosh_eq]
  nlinarith [sq_nonneg (Real.exp h - 1), Real.exp_pos (-h)]

private theorem cosh_le_exp_abs_aux (h : ℝ) : Real.cosh h ≤ Real.exp |h| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp h ≤ Real.exp |h| := Real.exp_le_exp.mpr (le_abs_self h)
  have h2 : Real.exp (-h) ≤ Real.exp |h| := Real.exp_le_exp.mpr (neg_le_abs h)
  linarith

public theorem LowerTerminal : Parisi.LowerTerminalStatement := by
  intro h
  unfold Parisi.Cascade.terminal
  have hc1 : 1 ≤ Real.cosh h := one_le_cosh_aux h
  have hpos : (0 : ℝ) < 2 * Real.cosh h := by linarith
  constructor
  · apply Real.log_pos
    linarith
  · have hle : 2 * Real.cosh h ≤ 2 * Real.exp |h| := by
      have := cosh_le_exp_abs_aux h
      linarith
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact hlog

end Parisi.Lower.Proofs

module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

public theorem nfLossArith : Parisi.nfLossArithStatement := by
  intro N ε α b δ g hN hε hα hαlo hb hδ hg
  obtain ⟨hα0, hα1⟩ := hα
  have hαpos : 0 < α := by linarith
  have hN1' : (1 : ℕ) ≤ N := hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1'
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hinv : 0 ≤ 1 / (N : ℝ) := by positivity

  have hfirst : (1 - α) * (1 - 1 / (N : ℝ)) ≤ 1 - α := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hα1.le) hinv]
  have hfirst' : 1 - α < ε / 2 := by linarith

  have hbA : b / α ≤ 2 * b := by
    rw [div_le_iff₀ hαpos]
    nlinarith [mul_nonneg hb (by linarith : (0 : ℝ) ≤ 2 * α - 1)]

  have hbB : (1 - α) / α * b ≤ b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hαpos]
    nlinarith [mul_nonneg hb (by linarith : (0 : ℝ) ≤ 2 * α - 1)]

  linarith

end Parisi.NearFull.Proofs

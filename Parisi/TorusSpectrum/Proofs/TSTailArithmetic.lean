module
public import Parisi.TorusSpectrum.Statements.Rank

namespace Parisi.TorusSpectrum.Proofs

private theorem tsTail_exp_mul_half (n u : ℝ) :
    Real.exp (-(n * u ^ 2)) * Real.exp (n * u ^ 2 / 2) = Real.exp (-(n * u ^ 2) / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

public theorem TSTailArithmetic : Parisi.TSTailArithmeticStatement := by
  intro n N u c a b hN hc ha hb
  have hsq : (-u) ^ 2 = u ^ 2 := by ring
  rw [hsq] at hb
  have hsum : a + b ≤ 2 * (N * Real.exp (n * u ^ 2 / 2)) := by linarith
  have hc' : c ≤ Real.exp (-(n * u ^ 2)) * (2 * (N * Real.exp (n * u ^ 2 / 2))) :=
    le_trans hc (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)
  have key : Real.exp (-(n * u ^ 2)) * (2 * (N * Real.exp (n * u ^ 2 / 2)))
      = 2 * Real.exp (-(n * u ^ 2) / 2) * N := by
    calc Real.exp (-(n * u ^ 2)) * (2 * (N * Real.exp (n * u ^ 2 / 2)))
        = 2 * (Real.exp (-(n * u ^ 2)) * Real.exp (n * u ^ 2 / 2)) * N := by ring
      _ = 2 * Real.exp (-(n * u ^ 2) / 2) * N := by rw [tsTail_exp_mul_half]
  rw [div_le_iff₀ hN]
  rw [key] at hc'
  exact hc'

end Parisi.TorusSpectrum.Proofs

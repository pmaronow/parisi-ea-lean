module
public import Parisi.TorusSpectrum.Statements.Bounds

namespace Parisi.TorusSpectrum.Proofs

private theorem modeEnergy_term (x y : ℂ) (a : ℝ)
    (h : ‖x‖ ≤ a * ‖y‖) : ‖x‖ ^ 2 ≤ a ^ 2 * ‖y‖ ^ 2 := by
  have h0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ h0 h 2
  rw [mul_pow] at hsq
  exact hsq

public theorem TSModeEnergy : Parisi.TSModeEnergyStatement := by
  unfold Parisi.TSModeEnergyStatement
  intro d L v w a h
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact modeEnergy_term _ _ a (h k)

end Parisi.TorusSpectrum.Proofs

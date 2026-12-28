module
public import Parisi.TorusSpectrum.Statements.Bounds

namespace Parisi.TorusSpectrum.Proofs

public theorem TSMeanEnergy : Parisi.TSMeanEnergyStatement := by
  intro d L v w a h
  have hN : (0 : ℝ) < (Fintype.card (Parisi.Torus d L) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold Parisi.mean at h
  unfold Parisi.Spatial.sizeSq
  rw [← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right hN).mp h

end Parisi.TorusSpectrum.Proofs

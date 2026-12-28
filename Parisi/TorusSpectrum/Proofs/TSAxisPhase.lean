module
public import Parisi.TorusSpectrum.Statements.Fourier

namespace Parisi.TorusSpectrum.Proofs

public theorem TSAxisPhase : Parisi.TSAxisPhaseStatement := by
  intro d L k i
  unfold Parisi.Spatial.wave
  rw [Fintype.prod_eq_single i]
  · simp [Parisi.axis]
  · intro j hj
    simp [Parisi.axis, hj]

end Parisi.TorusSpectrum.Proofs

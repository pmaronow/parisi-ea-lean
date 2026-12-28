module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

private lemma wave_axis_eq {d : Parisi.Dim} {L : Parisi.Side}
    (k : Parisi.Torus d L) (j : Parisi.Axis d) :
    Parisi.Spatial.wave k (Parisi.axis j) = ZMod.stdAddChar (k j) := by
  unfold Parisi.Spatial.wave
  rw [Fintype.prod_eq_single j]
  · simp [Parisi.axis]
  · intro i hi
    simp [Parisi.axis, hi]

public theorem SmAxisPhase : Parisi.SmAxisPhaseStatement := by
  intro d L k j
  unfold Parisi.smOsc
  rw [wave_axis_eq k j]

end Parisi.SpectralMoments.Proofs

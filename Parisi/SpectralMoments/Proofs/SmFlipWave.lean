module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

open Parisi Parisi.Spatial

private lemma smFlipFactor {N : ℕ} [NeZero N] (b : Bool) (x k : ZMod N) :
    ZMod.stdAddChar (x * (if b then -k else k)) =
      if b then starRingEnd ℂ (ZMod.stdAddChar (x * k)) else ZMod.stdAddChar (x * k) := by
  cases b
  · simp
  · simp [mul_neg, AddChar.map_neg_eq_conj]

public theorem SmFlipWave : Parisi.SmFlipWaveStatement := by
  unfold Parisi.SmFlipWaveStatement
  intro d L k s b
  unfold Parisi.Spatial.wave
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Parisi.permuteAxes, Equiv.refl_apply]
  exact smFlipFactor (b j) (s j) (k j)

end Parisi.SpectralMoments.Proofs

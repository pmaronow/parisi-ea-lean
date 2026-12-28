module
public import Parisi.TorusSpectrum.Statements.Rank

namespace Parisi.TorusSpectrum.Proofs

private lemma stdAddChar_norm_one' {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

public theorem TSCoordinate : Parisi.TSCoordinateStatement := by
  unfold Parisi.TSCoordinateStatement
  intro L a
  have hw : ‖ZMod.stdAddChar a‖ = 1 := stdAddChar_norm_one' a
  have h := Complex.abs_re_le_norm (ZMod.stdAddChar a)
  rw [hw] at h
  exact h

end Parisi.TorusSpectrum.Proofs

module
public import Parisi.TorusSpectrum.Statements.Port

namespace Parisi.TorusSpectrum.Proofs

public theorem TSInverseSumAdapter : Parisi.TSInverseSumAdapterStatement := by
  unfold Parisi.TSInverseSumAdapterStatement
  intro hchar
  unfold Parisi.TSInverseSumStatement
  intro d L g x
  rw [ZMod.piIDFT_apply_sum]
  have h1 : ∀ k, Parisi.Spatial.wave k x = ZMod.piAddChar L.val x k := fun k => by
    rw [hchar d L k x, ZMod.piAddChar_symm]
  simp only [h1]
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Parisi.TorusSpectrum.Proofs

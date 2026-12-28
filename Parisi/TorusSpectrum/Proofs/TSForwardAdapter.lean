module
public import Parisi.TorusSpectrum.Statements.Port

namespace Parisi.TorusSpectrum.Proofs

open scoped ComplexConjugate

public theorem TSForwardAdapter : Parisi.TSForwardAdapterStatement := by
  intro hC hW d L v k
  unfold Parisi.Spatial.ft
  rw [ZMod.piDFT_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hconj : Parisi.Spatial.wave k (-x) = conj (Parisi.Spatial.wave k x) :=
    (hW d L k).2.2.2.1 x
  have hchar : Parisi.Spatial.wave k x = ZMod.piAddChar L.val k x := hC d L k x
  rw [hconj, hchar, Complex.star_def, mul_comm]

end Parisi.TorusSpectrum.Proofs

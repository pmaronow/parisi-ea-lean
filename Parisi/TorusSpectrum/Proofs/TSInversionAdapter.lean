module
public import Parisi.TorusSpectrum.Statements.Port

namespace Parisi.TorusSpectrum.Proofs

public theorem TSInversionAdapter : Parisi.TSInversionAdapterStatement := by
  intro hF hI d L v x
  have h1 : ZMod.piIDFT (ZMod.piDFT (fun y => (v y : ℂ))) x = (v x : ℂ) :=
    congrFun (ZMod.piIDFT_piDFT (fun y => (v y : ℂ))) x
  rw [hI d L (ZMod.piDFT (fun y => (v y : ℂ))) x] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hF d L v k]

end Parisi.TorusSpectrum.Proofs

module
public import Parisi.TorusSpectrum.Statements.Fourier

namespace Parisi.TorusSpectrum.Proofs

public theorem TSFtSub : Parisi.TSFtSubStatement := by
  intro d L v w k
  unfold Parisi.Spatial.ft
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, sub_div]

end Parisi.TorusSpectrum.Proofs

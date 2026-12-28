module
public import Parisi.TorusSpectrum.Statements.Symbols

namespace Parisi.TorusSpectrum.Proofs

public theorem TSCenterAction : Parisi.TSCenterActionStatement := by
  intro d L v
  funext x
  simp only [Pi.sub_apply, Parisi.Spatial.act, Parisi.Spatial.centered, Parisi.mean,
    sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

end Parisi.TorusSpectrum.Proofs

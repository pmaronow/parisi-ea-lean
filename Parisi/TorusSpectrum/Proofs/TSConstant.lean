module
public import Parisi.TorusSpectrum.Statements.Symbols

namespace Parisi.TorusSpectrum.Proofs

public theorem TSConstant : Parisi.TSConstantStatement := by
  intro syn waves d L r k
  have hsyn := syn d L (fun _ => r) (fun j => if j = 0 then (r : ℂ) else 0) (by
    intro x
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      (waves d L x).2.1, mul_one])
  exact congrFun hsyn k

end Parisi.TorusSpectrum.Proofs

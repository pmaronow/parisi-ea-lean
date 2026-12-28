module
public import Parisi.Heat.Statements.Scalar
import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.VarianceDerivative

namespace Parisi.Heat.Proofs

public theorem RootZero : Parisi.Heat.RootZeroStatement := by
  intro g hH hA
  unfold Parisi.Heat.varDeriv
  rw [Real.sqrt_zero]
  exact OAI.IsingPerceptron.hasDerivWithinAt_sqrt_comp_zero hH hA

end Parisi.Heat.Proofs

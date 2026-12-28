module
public import Parisi.Gaussian.Statements.Transform

namespace Parisi.Gaussian.Proofs

public theorem GaussianSquaredCoefficients : Parisi.GaussianSquaredCoefficientsStatement := by
  intro I _ a c
  unfold Parisi.Local.sqNorm
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end Parisi.Gaussian.Proofs

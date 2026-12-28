module
public import Parisi.ScalarSmoothing.Statements.Kernel

namespace Parisi.ScalarSmoothing.Proofs

public theorem MomentIntegrable : Parisi.ScalarSmoothing.MomentIntegrableStatement := by
  intro θ hθ s _hs f hf h
  exact SpinGlass.integrable_exp_gaussianShift_of_lipschitzWith_one hf θ (Real.sqrt s) h hθ.1

end Parisi.ScalarSmoothing.Proofs

module
public import Parisi.ScalarSmoothing.Statements.Kernel

namespace Parisi.ScalarSmoothing.Proofs

public theorem MeanIntegrable : Parisi.ScalarSmoothing.MeanIntegrableStatement := by
  intro s _hs f hf h
  exact SpinGlass.integrable_gaussianShift_of_lipschitzWith_one hf (Real.sqrt s) h

end Parisi.ScalarSmoothing.Proofs

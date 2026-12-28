module
public import Parisi.ScalarSmoothing.Statements.Kernel

namespace Parisi.ScalarSmoothing.Proofs

public theorem ZeroAdapter : Parisi.ScalarSmoothing.ZeroAdapterStatement := by
  unfold Parisi.ScalarSmoothing.ZeroAdapterStatement
  intro hagree
  unfold Parisi.ScalarSmoothing.ZeroVarianceStatement
  intro θ hθ f hf
  have h := hagree θ hθ 0 le_rfl f hf
  rw [Real.toNNReal_zero] at h
  exact h.trans (SpinGlass.scalarGaussianTilt_zeroVariance θ f)

end Parisi.ScalarSmoothing.Proofs

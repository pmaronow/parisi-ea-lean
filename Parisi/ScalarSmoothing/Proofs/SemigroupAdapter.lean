module
public import Parisi.ScalarSmoothing.Statements.Kernel

namespace Parisi.ScalarSmoothing.Proofs

public theorem SemigroupAdapter : Parisi.ScalarSmoothing.SemigroupAdapterStatement := by
  unfold Parisi.ScalarSmoothing.SemigroupAdapterStatement
  intro hagree hlip
  unfold Parisi.ScalarSmoothing.SemigroupStatement
  intro θ hθ s hs f hf v hv
  have hinner : LipschitzWith 1 (smooth θ v f) := hlip θ hθ v hv f hf
  rw [hagree θ hθ s hs (smooth θ v f) hinner, hagree θ hθ v hv f hf,
    SpinGlass.scalarGaussianTilt_add θ s.toNNReal v.toNNReal f hf,
    ← Real.toNNReal_add hs hv, hagree θ hθ (s + v) (add_nonneg hs hv) f hf]

end Parisi.ScalarSmoothing.Proofs

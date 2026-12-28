module
public import Parisi.ScalarSmoothing.Statements.Kernel

namespace Parisi.ScalarSmoothing.Proofs

open MeasureTheory Set

private theorem smooth_apply_eq_tilt (hB : Parisi.ScalarSmoothing.BranchStatement)
    (θ s : ℝ) (hθ : 0 ≤ θ) (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) :
    Parisi.smooth θ s f x = SpinGlass.scalarGaussianTilt θ s.toNNReal f x := by
  have hm : Measurable f := hf.continuous.measurable
  rw [SpinGlass.scalarGaussianTilt_eq_standardNormal θ s.toNNReal hm x,
    Real.coe_toNNReal s hs]
  unfold Parisi.smooth
  exact hB θ hθ _ _

public theorem TiltAdapter : Parisi.ScalarSmoothing.TiltAdapterStatement := by
  intro hB θ hθ s hs f hf
  funext x
  exact smooth_apply_eq_tilt hB θ s hθ.1 hs hf x

end Parisi.ScalarSmoothing.Proofs

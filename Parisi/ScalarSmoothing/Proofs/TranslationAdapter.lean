module
public import Parisi.ScalarSmoothing.Statements.Kernel
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT002.Main

namespace Parisi.ScalarSmoothing.Proofs

private theorem lipschitzWith_one_add_const {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (c : ℝ) :
    LipschitzWith 1 (fun x => f x + c) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq, add_sub_add_right_eq_sub] using hf.dist_le_mul x y

public theorem TranslationAdapter : Parisi.ScalarSmoothing.TranslationAdapterStatement := by
  intro hAgree θ hθ s _hs f hf c h
  rw [hAgree θ hθ s _hs (fun x => f x + c) (lipschitzWith_one_add_const hf c),
    hAgree θ hθ s _hs f hf]
  exact congrFun (SpinGlass.W.WIT002.scalarGaussianTilt_add_const hf hθ.1 c s.toNNReal) h

end Parisi.ScalarSmoothing.Proofs

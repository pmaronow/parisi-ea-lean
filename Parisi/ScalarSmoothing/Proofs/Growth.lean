module
public import Parisi.ScalarSmoothing.Statements.Kernel

namespace Parisi.ScalarSmoothing.Proofs

private theorem abs_sub_zero_le_abs_of_lip {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) :
    |f x - f 0| ≤ |x| := by
  have h := hf.dist_le_mul x 0
  simpa [Real.dist_eq] using h

private theorem abs_apply_le_of_lip {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x : ℝ) :
    |f x| ≤ |f 0| + |x| := by
  have h1 := abs_sub_zero_le_abs_of_lip hf x
  have h2 := abs_add_le (f x - f 0) (f 0)
  rw [sub_add_cancel] at h2
  linarith

private theorem abs_affine_le (h z : ℝ) (s : ℝ) :
    |h + Real.sqrt s * z| ≤ |h| + Real.sqrt s * |z| := by
  have h1 := abs_add_le h (Real.sqrt s * z)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)] at h1
  exact h1

public theorem Growth : Parisi.ScalarSmoothing.GrowthStatement := by
  intro f hf s _hs h z
  have h1 := abs_apply_le_of_lip hf (h + Real.sqrt s * z)
  have h2 := abs_affine_le h z s
  linarith

end Parisi.ScalarSmoothing.Proofs

module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

private theorem smul_add_apply_signed (a : ℂ) (h k : C(Signed, ℂ)) (x : Signed) :
    (a • h + k) x = a * h x + k x := by
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]

public theorem TypicalContrastLinear : Parisi.TypicalContrastLinearStatement := by
  intro n a h k R
  unfold Parisi.Typical.contrast
  simp only [smul_add_apply_signed, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Parisi.Typical.Proofs

module
public import Parisi.ShiftedFields.Statements.Variation

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory

private theorem sfAbsMean_pointwise {Y : Type} [MeasurableSpace Y]
    (g f : Y → ℝ) (M : ℝ) (hf : ∀ x, |f x| ≤ M) (x : Y) :
    |g x * f x| ≤ M * |g x| := by
  have h := mul_le_mul_of_nonneg_left (hf x) (abs_nonneg (g x))
  rw [abs_mul, mul_comm M]
  exact h

public theorem sfAbsMean : Parisi.sfAbsMeanStatement := by
  intro Y _ μ g f M hg hgf hM hf
  calc |∫ x, g x * f x ∂μ| ≤ ∫ x, |g x * f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |g x| ∂μ :=
        integral_mono hgf.abs (hg.const_mul M) (fun x => sfAbsMean_pointwise g f M hf x)
    _ = M * ∫ x, |g x| ∂μ := integral_const_mul M _

end Parisi.ShiftedFields.Proofs

module
public import Parisi.MixedPairs.Statements.Range

namespace Parisi.MixedPairs.Proofs

private theorem scale_add_mixed (d : Parisi.Dim) (x y : ℝ) :
    Parisi.scale d (x + y) = Parisi.scale d x * Parisi.scale d y := by
  unfold Parisi.scale
  rw [← Real.exp_add]
  congr 1
  ring

private theorem scale_ne_zero_mixed (d : Parisi.Dim) (x : ℝ) : Parisi.scale d x ≠ 0 := by
  unfold Parisi.scale
  exact (Real.exp_pos _).ne'

private theorem scale_two_mul_one_add_mixed (d : Parisi.Dim) (a : ℝ) :
    Parisi.scale d (2 * a + 1) = Parisi.scale d a * Parisi.scale d a * Parisi.scale d 1 := by
  have h : 2 * a + 1 = (a + a) + 1 := by ring
  rw [h, scale_add_mixed, scale_add_mixed]

public theorem MixedPairsScaleCancel : Parisi.MixedPairsScaleCancelStatement := by
  intro d _ a
  have ha : Parisi.scale d a ≠ 0 := scale_ne_zero_mixed d a
  have haa : Parisi.scale d a * Parisi.scale d a ≠ 0 := mul_ne_zero ha ha
  rw [scale_two_mul_one_add_mixed, mul_inv, pow_two]
  exact mul_inv_cancel_left₀ haa _

end Parisi.MixedPairs.Proofs

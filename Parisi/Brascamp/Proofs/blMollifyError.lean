module
public import Parisi.Brascamp.Statements.Approximation

namespace Parisi.Brascamp.Proofs

open MeasureTheory
open FunctionalInequalities.Energy.Euclidean.LipschitzApproximation

private theorem blMollifyError_coe_toNNReal (L : ℝ) (hL : 0 ≤ L) :
    ((L.toNNReal : NNReal) : ℝ) = L :=
  Real.coe_toNNReal L hL

private theorem blMollifyError_two_mul_half (r : ℝ) : (2 : ℝ) * (r / 2) = r := by
  ring

public theorem blMollifyError : Parisi.blMollifyErrorStatement := by
  unfold Parisi.blMollifyErrorStatement
  intro I _ r L f hr hL hf x
  have hr2 : (0 : ℝ) < r / 2 := half_pos hr
  have hy : (Parisi.blRaw I) ((Parisi.blRaw I).symm x) = x :=
    (Parisi.blRaw I).apply_symm_apply x
  have h := norm_mollify_sub_le volume hr2 hf ((Parisi.blRaw I).symm x)
  simp only [Function.comp_apply, hy] at h
  rw [Real.norm_eq_abs, blMollifyError_coe_toNNReal L hL, blMollifyError_two_mul_half r] at h
  show |mollify volume (r / 2) (f ∘ Parisi.blRaw I) ((Parisi.blRaw I).symm x) - f x| ≤ L * r
  exact h

end Parisi.Brascamp.Proofs

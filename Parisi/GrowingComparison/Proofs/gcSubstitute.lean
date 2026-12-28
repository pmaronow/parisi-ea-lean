module
public import Parisi.GrowingComparison.Statements.Iteration

namespace Parisi.GrowingComparison.Proofs

private lemma mul_le_of_unit_nonneg {r v E : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hv : v ≤ E) (hE : 0 ≤ E) : r * v ≤ E := by
  rcases le_total 0 v with h | h
  · have h1 : r * v ≤ 1 * v := mul_le_mul_of_nonneg_right hr1 h
    linarith
  · have h1 : 0 ≤ r * (-v) := mul_nonneg hr (neg_nonneg.mpr h)
    linarith

public theorem gcSubstitute : Parisi.gcSubstituteStatement := by
  unfold Parisi.gcSubstituteStatement
  intro b K t g' u v E r z ht hg hE hbK hu hv hr hr1 hz

  have h1 : b * t * g' ≤ K * t * g' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbK ht) hg

  have h2 : r * z ≤ r * (2 * b * g' + v) := mul_le_mul_of_nonneg_left hz hr

  have h3 : r * v ≤ E := mul_le_of_unit_nonneg hr hr1 hv hE

  have h4 : r * (b * g') ≤ r * (K * g') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbK hg) hr
  nlinarith [h1, h2, h3, h4, hu]

end Parisi.GrowingComparison.Proofs

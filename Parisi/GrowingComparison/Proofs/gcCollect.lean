module
public import Parisi.GrowingComparison.Statements.Iteration

namespace Parisi.GrowingComparison.Proofs

private theorem gc_coeff_le (K t : ℝ) (hK : 128 ≤ K) (ht : 0 ≤ t) :
    4 * K * t ≤ 8 * K ^ 2 * t := by
  have hK0 : 0 ≤ K := by linarith
  have h1 : 4 * K ≤ 8 * K ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 ht

private theorem gc_r_le (K s r : ℝ) (hK : 128 ≤ K) (hr : r ≤ K * s) :
    8 * K * r ≤ 8 * K ^ 2 * s := by
  have hK0 : 0 ≤ 8 * K := by linarith
  have h1 : 8 * K * r ≤ 8 * K * (K * s) := mul_le_mul_of_nonneg_left hr hK0
  have h2 : 8 * K * (K * s) = 8 * K ^ 2 * s := by ring
  linarith

public theorem gcCollect : Parisi.gcCollectStatement := by
  intro K t s r g' hK ht hg hr
  have h2 := gc_coeff_le K t hK ht
  have h3 := gc_r_le K s r hK hr
  have hsum : 4 * K * t + 8 * K * r ≤ 8 * K ^ 2 * (t + s) := by
    have e : 8 * K ^ 2 * (t + s) = 8 * K ^ 2 * t + 8 * K ^ 2 * s := by ring
    rw [e]
    linarith
  exact mul_le_mul_of_nonneg_right hsum hg

end Parisi.GrowingComparison.Proofs

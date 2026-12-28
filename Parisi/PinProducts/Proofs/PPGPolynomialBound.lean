module
public import Parisi.PinProducts.Statements.Gaussian

namespace Parisi.PinProducts.Proofs

private theorem ppg_poly_aux (t : ℝ) (ht : 0 < t) (D x y : ℝ) (hD : 1 ≤ D)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ D / (2 * t)) :
    x ^ 2 + 6 * x * y + 3 * y ^ 2 ≤ (1 + 3 / t + 3 / (4 * t ^ 2)) * D ^ 2 := by
  have h1 : 6 * x * y ≤ 6 * y := by nlinarith
  have h2 : 6 * y ≤ 3 * D / t := by
    have h2a : 6 * y ≤ 6 * (D / (2 * t)) := by linarith
    have h2b : 6 * (D / (2 * t)) = 3 * D / t := by ring
    linarith
  have hD2 : 3 * D ≤ 3 * D ^ 2 := by nlinarith
  have h3 : 3 * D / t ≤ 3 * D ^ 2 / t := div_le_div_of_nonneg_right hD2 ht.le
  have h4 : y ^ 2 ≤ (D / (2 * t)) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  have h5 : 3 * y ^ 2 ≤ 3 * (D / (2 * t)) ^ 2 := by linarith
  have h6 : 3 * (D / (2 * t)) ^ 2 = 3 / (4 * t ^ 2) * D ^ 2 := by ring
  have h7 : 3 * D ^ 2 / t = 3 / t * D ^ 2 := by ring
  have h8 : x ^ 2 ≤ 1 := by nlinarith
  have h9 : 1 ≤ D ^ 2 := by nlinarith
  have h10 : (1 + 3 / t + 3 / (4 * t ^ 2)) * D ^ 2
      = D ^ 2 + 3 / t * D ^ 2 + 3 / (4 * t ^ 2) * D ^ 2 := by ring
  rw [h10]
  linarith

public theorem PPGPolynomialBound : Parisi.PPGPolynomialBoundStatement := by
  intro t ht
  refine ⟨1 + 3 / t + 3 / (4 * t ^ 2), ?_, ?_⟩
  · have h1 : 0 ≤ 3 / t := by positivity
    have h2 : 0 ≤ 3 / (4 * t ^ 2) := by positivity
    linarith
  · intro d A B hA hB
    have hD : (1 : ℝ) ≤ (d.val : ℝ) := by
      have : 1 ≤ d.val := d.pos
      exact_mod_cast this
    have hx0 : 0 ≤ A ^ 2 := sq_nonneg A
    have hx1 : A ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg A) hA 2
      rw [sq_abs, one_pow] at h
      exact h
    have key := ppg_poly_aux t ht (d.val : ℝ) (A ^ 2) (B ^ 2) hD hx0 hx1 (sq_nonneg B) hB
    have e : A ^ 4 + 6 * A ^ 2 * B ^ 2 + 3 * B ^ 4
        = (A ^ 2) ^ 2 + 6 * A ^ 2 * B ^ 2 + 3 * (B ^ 2) ^ 2 := by ring
    rw [e]
    exact key

end Parisi.PinProducts.Proofs

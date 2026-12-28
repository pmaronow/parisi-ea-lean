module
public import Parisi.GrowingComparison.Statements.Close

namespace Parisi.GrowingComparison.Proofs

private lemma kt_le_k2R (K t R : ℝ) (hK : 128 ≤ K) (ht : 0 ≤ t) (htR : t ≤ R) :
    K * t ≤ K ^ 2 * R := by
  have hK0 : 0 ≤ K := by linarith
  have hR : 0 ≤ R := le_trans ht htR
  have h1 : K * t ≤ K * R := mul_le_mul_of_nonneg_left htR hK0
  have hKK : K ≤ K ^ 2 := by nlinarith
  have h2 : K * R ≤ K ^ 2 * R := mul_le_mul_of_nonneg_right hKK hR
  exact le_trans h1 h2

private lemma cross_le (K t R x y : ℝ) (hK : 128 ≤ K) (ht : 0 ≤ t) (htR : t ≤ R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    K * t * x + K * t * y ≤ K ^ 2 * R * x + K ^ 2 * R * y := by
  have hkt := kt_le_k2R K t R hK ht htR
  have hsum : 0 ≤ x + y := by linarith
  have h1 : K * t * (x + y) ≤ K ^ 2 * R * (x + y) := mul_le_mul_of_nonneg_right hkt hsum
  have e1 : K * t * (x + y) = K * t * x + K * t * y := by ring
  have e2 : K ^ 2 * R * (x + y) = K ^ 2 * R * x + K ^ 2 * R * y := by ring
  linarith

public theorem gcPinArithmetic : Parisi.gcPinArithmeticStatement := by
  intro Q e K R t x y E he hK ht htR hx hy
  have hc := cross_le K t R x y hK ht htR hx hy
  have hLHS : Q + e + (8 * K ^ 2 * R * (x + y) + 8 * E) + (K * t * x + E) + (K * t * y + E)
      = Q + e + 8 * K ^ 2 * R * (x + y) + (K * t * x + K * t * y) + 10 * E := by ring
  have hR' : 9 * K ^ 2 * R * (x + y) = 9 * (K ^ 2 * R * x + K ^ 2 * R * y) := by ring
  have hL8 : 8 * K ^ 2 * R * (x + y) = 8 * (K ^ 2 * R * x + K ^ 2 * R * y) := by ring
  rw [hLHS, hR', hL8]
  linarith

end Parisi.GrowingComparison.Proofs

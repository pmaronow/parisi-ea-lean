module
public import Parisi.ComparisonRecursion.Statements.Positive

namespace Parisi.ComparisonRecursion.Proofs

private theorem crSubtract_core (jo ja so sa tO tA d U Z H g0 g1 e : ℝ)
    (hd : 0 < d) (hU : 16 ≤ U) (hZ : 0 ≤ Z) (hH : 0 ≤ H)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (he : 0 ≤ e)
    (ho : |jo - (so + tO / d)| ≤ U ^ 2 * H)
    (ha : |ja - (sa + tA / d)| ≤ U ^ 2 * H)
    (hSo : |so| ≤ U * (U * e * g0 + H))
    (hSa : |sa| ≤ U * (U * e * g1 + H))
    (hT : |tO - tA| ≤ U * Z) :
    |jo - ja| ≤ U ^ 3 * (e * (g0 + g1) + H + Z / d) := by
  have hTd : |tO / d - tA / d| ≤ U * (Z / d) := by
    rw [← sub_div, abs_div, abs_of_pos hd, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hT hd.le
  have hP : 0 ≤ e * (g0 + g1) := mul_nonneg he (add_nonneg hg0 hg1)
  have hZd : 0 ≤ Z / d := div_nonneg hZ hd.le
  have hU0 : (0:ℝ) ≤ U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hU2 : U ^ 2 ≤ U ^ 3 := by nlinarith
  have hU3 : 2 * U ^ 2 + 2 * U ≤ U ^ 3 := by
    nlinarith [mul_nonneg hU0 (by linarith : (0:ℝ) ≤ U - 16), sq_nonneg U]
  have hUZ : U ≤ U ^ 3 := by nlinarith
  have k1 : U ^ 2 * (e * (g0 + g1)) ≤ U ^ 3 * (e * (g0 + g1)) :=
    mul_le_mul_of_nonneg_right hU2 hP
  have k2 : (2 * U ^ 2 + 2 * U) * H ≤ U ^ 3 * H :=
    mul_le_mul_of_nonneg_right hU3 hH
  have k3 : U * (Z / d) ≤ U ^ 3 * (Z / d) :=
    mul_le_mul_of_nonneg_right hUZ hZd
  have hdiff : jo - ja
      = (jo - (so + tO / d)) - (ja - (sa + tA / d)) + (so - sa) + (tO / d - tA / d) := by
    ring
  have bo := abs_le.mp ho
  have ba := abs_le.mp ha
  have bso := abs_le.mp hSo
  have bsa := abs_le.mp hSa
  have bt := abs_le.mp hTd
  rw [abs_le]
  constructor
  · nlinarith [bo.1, ba.2, bso.1, bsa.2, bt.1, k1, k2, k3]
  · nlinarith [bo.2, ba.1, bso.2, bsa.1, bt.2, k1, k2, k3]

public theorem CRSubtract : Parisi.CRSubtractStatement := by
  unfold Parisi.CRSubtractStatement
  intro J S T d U Z H g₀ g₁ e hd hU hZ hH hg0 hg1 he hJ hS0 hS1 hT
  exact crSubtract_core (J .original) (J .auxiliary) (S .original) (S .auxiliary)
    (T .original) (T .auxiliary) d U Z H g₀ g₁ e hd hU hZ hH hg0 hg1 he
    (hJ .original) (hJ .auxiliary) hS0 hS1 hT

end Parisi.ComparisonRecursion.Proofs

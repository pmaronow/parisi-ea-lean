module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial

private theorem crMix_numeric {β G H Q t : ℝ} (hβ : 16 ≤ β) (hG : G ≤ Q) (hH : H ≤ Q)
    (hQ : 0 ≤ Q) (ht : t ≤ β * G + 2 * H + 2 * (β ^ 3 * Q)) : t ≤ β ^ 4 * Q := by
  have h0 : 0 ≤ β := by linarith
  have h1 : β * G ≤ β * Q := mul_le_mul_of_nonneg_left hG h0
  have h3 : 0 ≤ β ^ 3 := pow_nonneg h0 3
  have hm : β ^ 3 * 14 ≤ β ^ 3 * (β - 2) := mul_le_mul_of_nonneg_left (by linarith) h3
  have hb : β ≤ β ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ β - 1))
      (by linarith : (0:ℝ) ≤ β + 1)]
  have hK : β + 2 + 2 * β ^ 3 ≤ β ^ 4 := by nlinarith [hm, hb]
  have h4 : (β + 2 + 2 * β ^ 3) * Q ≤ β ^ 4 * Q := mul_le_mul_of_nonneg_right hK hQ
  nlinarith [h1, h4, ht, hH]

public theorem CRMix : Parisi.CRMixStatement := by
  intro p d L B c A K m n v R hcase J X Y hJ hX hY
  have hbase : CRBase p d L := hcase.data.base
  have hβ : 16 ≤ budget d K m := hcase.num.base
  have hsup : discrepancyFacts p B := (hbase.sup B).1
  have hdisc : ∀ n' v' R' : ℕ, 0 ≤ discrepancy p B n' v' R' :=
    fun n' v' R' => (hsup n' v' R').2.1
  have hgnn : ∀ i, 0 ≤ g p d L i := hbase.grad
  have hGnn : 0 ≤ gSum p d L := add_nonneg (hgnn _) (hgnn _)
  have hGsum : gSum p d L = g p d L .original + g p d L .auxiliary := rfl
  have hHnn : 0 ≤ crH d K m :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdT : 0 ≤ discrepancy p B (enlarge (c+1) m n) (enlarge (c+1) m v)
      (growRadius (c+1) m R) / (d.val : ℝ) :=
    div_nonneg (hdisc _ _ _) (Nat.cast_nonneg _)
  have hGQ : gSum p d L ≤ crCharge p B (c+1) K 1 m n v R := by
    unfold crCharge
    linarith
  have hHQ : crH d K m ≤ crCharge p B (c+1) K 1 m n v R := by
    unfold crCharge
    linarith
  have hQnn : 0 ≤ crCharge p B (c+1) K 1 m n v R := le_trans hGnn hGQ

  have hwone : w d (len ([] : Chain d L)) = 1 := by
    simp [w, len]
  have hX' : ∀ i, |X i| ≤ budget d K m * g p d L i + crH d K m := by
    intro i
    have h := hX i
    rw [hwone, mul_one] at h
    exact h
  have hXd : |X .original - X .auxiliary| ≤ budget d K m * gSum p d L + 2 * crH d K m := by
    have h1 := abs_le.mp (hX' .original)
    have h2 := abs_le.mp (hX' .auxiliary)
    rw [abs_le, hGsum, mul_add]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hZQ : crCharge p B c K (eta d) m (n+4*m) (v+6*m+1) (R+1) ≤
      crCharge p B (c+1) K 1 m n v R := hcase.fit
  have hβ3 : 0 ≤ budget d K m ^ 3 := pow_nonneg (by linarith) 3
  have hYQ : |Y .original - Y .auxiliary| ≤ budget d K m ^ 3 * crCharge p B (c+1) K 1 m n v R :=
    le_trans hY (mul_le_mul_of_nonneg_left hZQ hβ3)
  have hJd : J .original - J .auxiliary
      = (X .original - X .auxiliary) + 2 * (Y .original - Y .auxiliary) := by
    rw [hJ .original, hJ .auxiliary]
    ring
  have hsum : |(X .original - X .auxiliary) + 2 * (Y .original - Y .auxiliary)|
      ≤ |X .original - X .auxiliary| + |2 * (Y .original - Y .auxiliary)| :=
    abs_add_le _ _
  have hY2 : |2 * (Y .original - Y .auxiliary)|
      ≤ 2 * (budget d K m ^ 3 * crCharge p B (c+1) K 1 m n v R) := by
    have h := abs_le.mp hYQ
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have ht : |J .original - J .auxiliary| ≤ budget d K m * gSum p d L + 2 * crH d K m
      + 2 * (budget d K m ^ 3 * crCharge p B (c+1) K 1 m n v R) := by
    rw [hJd]
    linarith [hsum, hY2, hXd]
  exact crMix_numeric hβ hGQ hHQ hQnn ht

end Parisi.ComparisonRecursion.Proofs

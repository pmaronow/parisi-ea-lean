module
public import Parisi.ComparisonRecursion.Statements.Telescope

namespace Parisi.ComparisonRecursion.Proofs

open Spatial Contracts

private theorem crTotal_core (U Q s a v : ℝ) (hU : 16 ≤ U)
    (hav : a ≤ v) (hvU : v ≤ U) (hQ : 0 ≤ Q) (hs : s ≤ Q) :
    s + a * (U ^ 8 * Q) ≤ U ^ 10 * Q := by
  have hU0 : 0 ≤ U := by linarith
  have h9 : 1 ≤ U ^ 9 := one_le_pow₀ (by linarith)
  have hU8Q : 0 ≤ U ^ 8 * Q := mul_nonneg (pow_nonneg hU0 8) hQ
  have h1 : a * (U ^ 8 * Q) ≤ U * (U ^ 8 * Q) :=
    mul_le_mul_of_nonneg_right (le_trans hav hvU) hU8Q
  have h2 : U * (U ^ 8 * Q) = U ^ 9 * Q := by ring
  have h3 : U ^ 9 * 16 ≤ U ^ 9 * U := mul_le_mul_of_nonneg_left hU (by linarith)
  have h4 : U ^ 10 = U ^ 9 * U := by ring
  have h5 : (U ^ 9 + 1) * Q ≤ U ^ 10 * Q :=
    mul_le_mul_of_nonneg_right (by linarith) hQ
  have h6 : (U ^ 9 + 1) * Q = U ^ 9 * Q + Q := by ring
  linarith

public theorem CRTotal : Parisi.CRTotalStatement := by
  unfold Parisi.CRTotalStatement
  intro p d L B c A K m n v R h Z W hZ U Q
  have hnum : CRNumbers p d K m n v R := h.num

  have hG : 0 ≤ gSum p d L := by
    unfold gSum
    have hg := h.data.base.grad
    have h1 := hg .original
    have h2 := hg .auxiliary
    linarith

  have hdf : discrepancyFacts p B := (h.data.base.sup B).1
  have hD : 0 ≤ discrepancy p B (enlarge (c+1) m n) (enlarge (c+1) m v)
      (growRadius (c+1) m R) := (hdf _ _ _).2.1
  have hH : 0 ≤ crH d K m := by
    unfold crH
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdiv : 0 ≤ discrepancy p B (enlarge (c+1) m n) (enlarge (c+1) m v)
      (growRadius (c+1) m R) / (d.val : ℝ) := div_nonneg hD (Nat.cast_nonneg _)
  have hQeq : Q = 1 * gSum p d L + crH d K m +
      discrepancy p B (enlarge (c+1) m n) (enlarge (c+1) m v)
        (growRadius (c+1) m R) / (d.val : ℝ) := rfl
  have hcQ : crH d K m ≤ Q := by
    rw [hQeq]
    linarith
  have hQ : 0 ≤ Q := le_trans hH hcQ

  have hh1 : (1 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast d.pos
  have hexp : -(m : ℝ) ≤ K - (m : ℝ) / 2 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [h.data.kpos]
  have hmono : Real.rpow (d.val : ℝ) (-(m : ℝ)) ≤ crH d K m := by
    unfold crH
    exact Real.rpow_le_rpow_of_exponent_le hh1 hexp
  have hs : smallError d ≤ Q := le_trans hnum.small (le_trans hmono hcQ)

  have hav : ((Z \ W).card : ℝ) ≤ (v : ℝ) := by
    have hsub : (Z \ W).card ≤ Z.card := Finset.card_le_card Finset.sdiff_subset
    exact_mod_cast hsub.trans hZ
  exact crTotal_core U Q _ _ _ hnum.base hav hnum.count hQ hs

end Parisi.ComparisonRecursion.Proofs

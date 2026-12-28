module
public import Parisi.NeighborPair.Statements.Counting

public section
namespace Parisi

theorem npCollisionFraction_of_count (hc : npCollisionCountStatement) :
    npCollisionFractionStatement := by
  intro V _ x z A B n hn hA hB
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h : ((npBad x z A B).card : ℝ) ≤ 3 * (n : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (hc V x z A B n hA hB)
  rw [Finset.card_product, hA, hB, Nat.cast_mul]
  refine (div_le_div_of_nonneg_right h (mul_pos hp hp).le).trans ?_
  rw [div_mul_eq_div_div, mul_div_cancel_right₀ _ hp.ne']

theorem npExceptionalMean_of_sum (hd : npMeanDeviationStatement)
    (hs : npExceptionalSumStatement) : npExceptionalMeanStatement := by
  intro I _ S E m f r hS hE hr hg hb
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have h := hs I S E (fun i => |m - f i|) r hE hr hg hb
  refine (hd I S m f hS).trans ((div_le_div_of_nonneg_right h hp.le).trans ?_)
  rw [add_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc]

theorem npProductMean_of_fraction (hf : npCollisionFractionStatement)
    (hm : npExceptionalMeanStatement) (hr : npRateStatement) : npProductMeanStatement := by
  intro V _ x z A B d m f C hd hA hB hC hg hb
  have hn : 0 < 2 * d := Nat.mul_pos (by exact Nat.succ_pos 1) hd
  have hS : (A ×ˢ B).Nonempty :=
    (Finset.card_pos.mp (hA.symm ▸ hn : 0 < A.card)).product
      (Finset.card_pos.mp (hB.symm ▸ hn : 0 < B.card))
  have hE : npBad x z A B ⊆ A ×ˢ B := Finset.filter_subset _ _
  have hq := hf V x z A B (2 * d) hn hA hB
  rw [Nat.cast_mul, Nat.cast_ofNat] at hq
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hC' := div_nonneg hC.le (Real.sqrt_nonneg (d : ℝ))
  exact (hm _ _ _ m f _ hS hE (add_nonneg hC' hC') hg hb).trans (hr _ C _ hd' hq)

end Parisi

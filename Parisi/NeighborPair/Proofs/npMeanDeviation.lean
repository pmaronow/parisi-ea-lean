module
public import Parisi.NeighborPair.Statements.Counting

namespace Parisi.NeighborPair.Proofs

private theorem npMeanDeviation_identity {I : Type} (S : Finset I) (m : ℝ) (f : I → ℝ)
    (hS : 0 < (S.card : ℝ)) :
    m - (∑ i ∈ S, f i) / S.card = (∑ i ∈ S, (m - f i)) / S.card := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hS.ne']

public theorem npMeanDeviation : Parisi.npMeanDeviationStatement := by
  intro I S m f hS
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  rw [npMeanDeviation_identity S m f hpos, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs (fun i => m - f i) S) hpos.le

end Parisi.NeighborPair.Proofs

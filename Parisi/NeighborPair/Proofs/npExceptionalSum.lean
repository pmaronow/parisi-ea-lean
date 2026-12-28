module
public import Parisi.NeighborPair.Statements.Counting

namespace Parisi.NeighborPair.Proofs

public theorem npExceptionalSum : Parisi.npExceptionalSumStatement := by
  unfold Parisi.npExceptionalSumStatement
  intro I _ S E g r hES hr hN hE
  have hsplit : (∑ i ∈ S \ E, g i) + (∑ i ∈ E, g i) = ∑ i ∈ S, g i :=
    Finset.sum_sdiff hES
  have h1 : ∑ i ∈ S \ E, g i ≤ ∑ i ∈ S \ E, r :=
    Finset.sum_le_sum fun i hi =>
      hN i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  have h2 : ∑ i ∈ E, g i ≤ ∑ i ∈ E, (2 : ℝ) := Finset.sum_le_sum hE
  have hc : ((S \ E).card : ℝ) ≤ (S.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  have h3 : ((S \ E).card : ℝ) * r ≤ (S.card : ℝ) * r :=
    mul_le_mul_of_nonneg_right hc hr
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end Parisi.NeighborPair.Proofs

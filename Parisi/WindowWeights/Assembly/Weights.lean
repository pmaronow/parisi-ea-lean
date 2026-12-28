module
public import Parisi.WindowWeights.Statements.Weights

public section
namespace Parisi
open Contracts Main

theorem wwWeights_of_mass_abs_square
    (hw : wwWindowMassStatement) (ha : wwAbsDiffStatement)
    (hs : wwSquareDiffStatement) : wwWeightsStatement := by
  intro ht d L x A
  have h := ht ⟨1, 1, zero_lt_one, zero_lt_one⟩ d L
  obtain ⟨hpos, hsum, hsq⟩ := hw _ A
  have hk := h.1.2.1 x
  have hrow := h.2.2.1 x
  refine ⟨?_, ha _ (wwUniform A) (torusK d L x) hpos hk hsum hrow.1, ?_⟩
  · change (∑ y, (wwUniform A y - torusK d L x y)) = 0
    rw [Finset.sum_sub_distrib, hsum, hrow.1, sub_self]
  · exact (hs _ (wwUniform A) (torusK d L x) hpos hk).trans_eq
      (congrArg₂ (· + ·) hsq hrow.2.2.1)

theorem wwDifference_of_action
    (ha : wwWindowActionStatement) : wwDifferenceStatement := by
  intro ht hr d L x A σ i j
  have hA := (hr.2.2.2.1 _ A).2.2.2 σ i j
  have hx := (ht ⟨1, 1, zero_lt_one, zero_lt_one⟩ d L).2.2.1 x
  rw [hA, ← ha _ A (u σ i j), ← hx.2.2.2 σ i j]
  change (∑ y, wwUniform A y * u σ i j y) - (∑ y, torusK d L x y * u σ i j y) =
    ∑ y, (wwUniform A y - torusK d L x y) * u σ i j y
  simp only [sub_mul, Finset.sum_sub_distrib]

end Parisi

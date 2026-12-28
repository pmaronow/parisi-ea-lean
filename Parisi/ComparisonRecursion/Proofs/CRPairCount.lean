module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

private theorem crPairs_card_le_sq (k : ℕ) :
    (Parisi.crPairs k).card ≤ k * k := by
  unfold Parisi.crPairs
  calc (((Finset.range k) ×ˢ (Finset.range k)).filter
          (fun z : ℕ × ℕ => z.2 < z.1)).card
      ≤ ((Finset.range k) ×ˢ (Finset.range k)).card :=
        Finset.card_filter_le _ _
    _ = k * k := by rw [Finset.card_product, Finset.card_range]

private theorem crPairs_card_le_real (n m : ℕ) :
    (((Parisi.crPairs (n+4*m)).card : ℕ) : ℝ) ≤ ((n:ℝ)+4*m)*((n:ℝ)+4*m) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (crPairs_card_le_sq (n+4*m))
  push_cast at h
  exact h

public theorem CRPairCount : Parisi.CRPairCountStatement := by
  unfold Parisi.CRPairCountStatement
  intro p d K m n v R h
  have hsq : ((n:ℝ)+4*m)*((n:ℝ)+4*m) ≤ ((n:ℝ)+4*m+1)^2 := by
    nlinarith [show (0:ℝ) ≤ (n:ℝ)+4*m from by positivity]
  exact le_trans (crPairs_card_le_real n m) (le_trans hsq h.pairs)

end Parisi.ComparisonRecursion.Proofs

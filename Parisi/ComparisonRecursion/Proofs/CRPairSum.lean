module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

private theorem crPairs_sum_rows (k : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ z ∈ Parisi.crPairs k, f z) =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if j < i then f (i, j) else 0 := by
  unfold Parisi.crPairs
  rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]

private theorem row_filter_sum (k i : ℕ) (hi : i < k) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range k, (if j < i then g j else 0) = ∑ j ∈ Finset.range i, g j := by
  have h : (Finset.range k).filter (fun j => j < i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_trans h hi, h⟩
  rw [← h, Finset.sum_filter]

public theorem CRPairSum : Parisi.CRPairSumStatement := by
  unfold Parisi.CRPairSumStatement
  intro k f
  rw [crPairs_sum_rows]
  apply Finset.sum_congr rfl
  intro i hi
  exact row_filter_sum k i (Finset.mem_range.mp hi) (fun j => f (i, j))

end Parisi.ComparisonRecursion.Proofs

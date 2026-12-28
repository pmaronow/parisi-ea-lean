module
public import Parisi.WeightedInterpolation.Statements.Finite

namespace Parisi.WeightedInterpolation.Proofs

theorem row_diff_le_aux {S : Type} [Fintype S] (r : S → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (A B : Matrix S S ℝ) (D : ℝ) (hBA : ∀ i j, B i j ≤ A i j)
    (hD : ∀ i, A i i - B i i ≤ D) (i : S) :
    Parisi.WeightedInterpolation.row r A i - Parisi.WeightedInterpolation.row r B i ≤ r i * D := by
  unfold Parisi.WeightedInterpolation.row
  have hnn : 0 ≤ ∑ j, r j * (A i j - B i j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hr0 j) (sub_nonneg.mpr (hBA i j))
  have hsplit : r i * (A i i - ∑ j, r j * A i j) - r i * (B i i - ∑ j, r j * B i j)
      = r i * (A i i - B i i) - r i * ∑ j, r j * (A i j - B i j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have h1 : r i * (A i i - B i i) ≤ r i * D := mul_le_mul_of_nonneg_left (hD i) (hr0 i)
  have h2 : 0 ≤ r i * ∑ j, r j * (A i j - B i j) := mul_nonneg (hr0 i) hnn
  linarith

public theorem CostOrder : Parisi.WeightedInterpolation.CostOrderStatement := by
  unfold Parisi.WeightedInterpolation.CostOrderStatement
  intro S _ r hr0 hr1 A B D hBA hD
  unfold Parisi.WeightedInterpolation.cost
  rw [← Finset.sum_sub_distrib]
  calc ∑ i, (Parisi.WeightedInterpolation.row r A i - Parisi.WeightedInterpolation.row r B i)
      ≤ ∑ i, r i * D :=
        Finset.sum_le_sum fun i _ => row_diff_le_aux r hr0 A B D hBA hD i
    _ = D := by rw [← Finset.sum_mul, hr1, one_mul]

end Parisi.WeightedInterpolation.Proofs

module
public import Parisi.WindowWeights.Statements.Quadratic

namespace Parisi.WindowWeights.Proofs

private theorem wwResidualEntry_bound {V : Type} [DecidableEq V] (w : V → ℝ)
    (M : V → V → ℝ) (m ε : ℝ) (hε : 0 ≤ ε)
    (hM : ∀ y z, w y ≠ 0 → w z ≠ 0 → y ≠ z → |M y z - m| ≤ ε) (y z : V) :
    |Parisi.wwOffDiagonal w M m y z| ≤ |w y| * |w z| * ε := by
  have hrhs : 0 ≤ |w y| * |w z| * ε :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hε
  unfold Parisi.wwOffDiagonal
  split_ifs with hyz
  · rw [abs_zero]
    exact hrhs
  · by_cases hy : w y = 0
    · have h0 : |w y * w z * (M y z - m)| = 0 := by
        rw [hy]
        simp
      rw [h0]
      exact hrhs
    · by_cases hz : w z = 0
      · have h0 : |w y * w z * (M y z - m)| = 0 := by
          rw [hz]
          simp
        rw [h0]
        exact hrhs
      · rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM y z hy hz hyz)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))

public theorem wwResidualEntry : Parisi.wwResidualEntryStatement := by
  intro V _ w M m ε hε hM y z
  exact wwResidualEntry_bound w M m ε hε hM y z

end Parisi.WindowWeights.Proofs

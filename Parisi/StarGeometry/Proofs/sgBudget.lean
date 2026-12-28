module
public import Parisi.StarGeometry.Statements.Rates

namespace Parisi.StarGeometry.Proofs

private theorem natBudget_bounds (m n : ℕ) :
    m * n ≤ Parisi.Spatial.starBudget m n ∧ 2 ≤ Parisi.Spatial.starBudget m n := by
  have hdef : Parisi.Spatial.starBudget m n = 2 * m * (n + m + 1) + 2 := rfl
  rw [hdef]
  have h1 : m * n ≤ m * (n + m + 1) := Nat.mul_le_mul_left m (by omega)
  have h2 : 2 * m * (n + m + 1) = 2 * (m * (n + m + 1)) := by ring
  constructor
  · omega
  · omega

private theorem natBudget_sq (m n : ℕ) :
    m * n ≤ (Parisi.Spatial.starBudget m n) ^ 2 := by
  obtain ⟨hle, h2⟩ := natBudget_bounds m n
  generalize Parisi.Spatial.starBudget m n = B at hle h2 ⊢
  have hBB : B ≤ B ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right B (by omega)
  exact le_trans hle hBB

public theorem sgBudget : Parisi.sgBudgetStatement := by
  intro m n
  exact_mod_cast natBudget_sq m n

end Parisi.StarGeometry.Proofs

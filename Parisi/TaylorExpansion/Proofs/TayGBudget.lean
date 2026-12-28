module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi Spatial

private lemma tayGScale_eq_two_pow (m : ℕ) : tayGScale m = (2 : ℝ) ^ (4 * m) := by
  show (4 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (4 * m)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  congr 1
  ring

private lemma wordCost_two_mul (C : ℝ) (n m : ℕ) :
    wordCost (2 * C) n m = (2 : ℝ) ^ (4 * m) * wordCost C n m := by
  unfold wordCost
  rw [← mul_pow]
  congr 1
  ring

public theorem TayGBudget : Parisi.TayGBudgetStatement := by
  unfold Parisi.TayGBudgetStatement
  intro C n m W hW
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * m) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hW.1 hpos
  rw [← wordCost_two_mul] at h1
  rw [tayGScale_eq_two_pow]
  refine ⟨h1, ?_⟩
  linarith

end Parisi.TaylorExpansion.Proofs

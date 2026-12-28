module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

open Parisi

private theorem tayJPrice_nonneg (t : ℝ) (ht : 0 < t) :
    ∀ (j n : ℕ), 0 ≤ tayJPrice t j n := by
  intro j
  induction j with
  | zero =>
    intro n
    simp [tayJPrice]
  | succ j ih =>
    intro n
    rw [tayJPrice]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.le) (sq_nonneg _))
      (ih (n + 2))

public theorem TayJProductBound : Parisi.TayJProductBoundStatement := by
  intro t H r ht hH hcap j
  induction j with
  | zero =>
    intro n _
    simp [tayJPrice]
  | succ j ih =>
    intro n hn
    have hn_le : n ≤ r := by omega
    have h1 : 2 * t * (n : ℝ) ^ 2 ≤ H := hcap n hn_le
    have h2 : tayJPrice t j (n + 2) ≤ H ^ j := ih (n + 2) (by omega)
    have h3 : 0 ≤ tayJPrice t j (n + 2) := tayJPrice_nonneg t ht j (n + 2)
    rw [tayJPrice, pow_succ' H j]
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (mul_le_mul_of_nonneg_left h2 hH)

end Parisi.TaylorExpansion.Proofs

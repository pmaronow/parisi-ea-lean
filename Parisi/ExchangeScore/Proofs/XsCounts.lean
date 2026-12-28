module
public import Parisi.ExchangeScore.Statements.Rows

namespace Parisi.ExchangeScore.Proofs

private theorem choose_step_real (n : ℕ) :
    (((n + 1 + 1).choose 2 : ℕ) : ℝ) = (((n + 1).choose 2 : ℕ) : ℝ) + ((n : ℝ) + 1) := by
  have h : (n + 1 + 1).choose (1 + 1) = (n + 1).choose 1 + (n + 1).choose (1 + 1) :=
    Nat.choose_succ_succ' (n + 1) 1
  rw [Nat.choose_one_right] at h
  have h2 : (n + 1 + 1).choose 2 = (n + 1) + (n + 1).choose 2 := h
  rw [h2]
  push_cast
  ring

private theorem xs_counts_pair (n : ℕ) :
    (∑ b ∈ Finset.range n, (b : ℝ)) + (n : ℝ) ^ 2 + (((n + 1).choose 2 : ℕ) : ℝ) = 2 * (n : ℝ) ^ 2 ∧
    2 * (((n + 1).choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    have h0 : (0 + 1).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by norm_num)
    refine ⟨?_, ?_⟩ <;> rw [h0] <;> simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs := choose_step_real m
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [Finset.sum_range_succ, hc, hs]
    constructor
    · linear_combination h1
    · linear_combination h2

public theorem XsCounts : Parisi.XsCountsStatement := by
  intro n
  exact xs_counts_pair n

end Parisi.ExchangeScore.Proofs

module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

private theorem sq_of_abs_eq_one {x : ℝ} (h : |x| = 1) : x ^ 2 = 1 := by
  rw [← sq_abs, h]
  norm_num

private theorem xsSquare_of_sq (f : ℕ → ℝ) (hf : ∀ a, f a ^ 2 = 1) (n : ℕ) :
    (∑ a ∈ Finset.range n, f a) ^ 2 =
      (n : ℝ) + 2 * (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, f a * f b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ b ∈ Finset.range (n + 1), ∑ a ∈ Finset.range b, f a * f b =
        ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, f a * f b +
          (∑ a ∈ Finset.range n, f a) * f n := by
      rw [Finset.sum_range_succ, Finset.sum_mul]
    rw [Finset.sum_range_succ, hrow]
    push_cast
    linear_combination ih + hf n

public theorem XsSquare : Parisi.XsSquareStatement := by
  intro n f hf
  exact xsSquare_of_sq f (fun a => sq_of_abs_eq_one (hf a)) n

end Parisi.ExchangeScore.Proofs

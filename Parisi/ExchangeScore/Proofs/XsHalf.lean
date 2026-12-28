module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

open Parisi

private theorem xsHalf_of_square_aux (n : ℕ) (hsq : xsSquare n)
    (hc : 2 * ((n+1).choose 2 : ℝ) = (n : ℝ) * (n+1)) : xsHalf n := by
  unfold xsHalf
  intro f hf
  have hb : f n ^ 2 = 1 := by
    have h := sq_abs (f n)
    simp only [hf n, one_pow] at h
    linarith
  have hS : (∑ a ∈ Finset.range n, f a) ^ 2 =
      (n : ℝ) + 2 * (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, f a * f b) := hsq f hf
  have hmix : ∑ a ∈ Finset.range n, f a * f n = (∑ a ∈ Finset.range n, f a) * f n := by
    rw [Finset.sum_mul]
  dsimp only [xsPairs]
  linear_combination hS - (n : ℝ) * hb + 2 * (n : ℝ) * hmix - (f n * f (n+1)) * hc

public theorem XsHalf : Parisi.XsHalfStatement := by
  unfold Parisi.XsHalfStatement
  intro n hsq hc
  exact xsHalf_of_square_aux n hsq hc

end Parisi.ExchangeScore.Proofs

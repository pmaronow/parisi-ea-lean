module
public import Parisi.SingleTransfer.Statements.Rotation
import Mathlib.Algebra.QuadraticDiscriminant

namespace Parisi.SingleTransfer.Proofs

private lemma rodisc_sq_le (D V M : ℝ)
    (h : ∀ q : ℝ, 0 ≤ V * (q * q) + (2 * D) * q + M ^ 2) :
    D ^ 2 ≤ V * M ^ 2 := by
  have hd : discrim V (2 * D) (M ^ 2) ≤ 0 := discrim_le_zero h
  unfold discrim at hd
  have hexp : (2 * D) ^ 2 - 4 * V * M ^ 2 = 4 * (D ^ 2 - V * M ^ 2) := by ring
  linarith

private lemma rodisc_sq_bound (D V K n M : ℝ) (hV : V ≤ K * n)
    (h : ∀ q : ℝ, 0 ≤ V * (q * q) + (2 * D) * q + M ^ 2) :
    D ^ 2 ≤ K * n * M ^ 2 := by
  have h1 : D ^ 2 ≤ V * M ^ 2 := rodisc_sq_le D V M h
  have h2 : V * M ^ 2 ≤ K * n * M ^ 2 :=
    mul_le_mul_of_nonneg_right hV (sq_nonneg M)
  linarith

private lemma rodisc_abs (D K n M : ℝ) (hK : 0 ≤ K) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (h : D ^ 2 ≤ K * n * M ^ 2) :
    |D| ≤ Real.sqrt K * Real.sqrt n * M := by
  have hb : 0 ≤ Real.sqrt K * Real.sqrt n * M :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg n)) hM
  refine abs_le_of_sq_le_sq ?_ hb
  rw [mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hn]
  exact h

public theorem StRoDisc : Parisi.StRoDiscStatement := by
  intro D V K n M hK hn hM hV h
  exact rodisc_abs D K n M hK hn hM (rodisc_sq_bound D V K n M hV h)

end Parisi.SingleTransfer.Proofs

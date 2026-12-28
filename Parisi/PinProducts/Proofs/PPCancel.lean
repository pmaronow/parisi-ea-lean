module
public import Parisi.PinProducts.Statements.Finish

namespace Parisi.PinProducts.Proofs

private theorem one_le_factorial_mul (k : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    1 ≤ (k.factorial : ℝ) * R := by
  have hf : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  exact one_le_mul_of_one_le_of_one_le hf hR

private theorem abs_signed_multiplier (k : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    |(-1 : ℝ) ^ k * (k.factorial : ℝ) * R| = (k.factorial : ℝ) * R := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial), abs_of_nonneg hR0]

public theorem PPCancel : Parisi.PPCancelStatement := by
  intro k R x y a b N hR ha hb hN
  subst ha
  subst hb
  have hdiff : (-1 : ℝ) ^ k * (k.factorial : ℝ) * R * x
      - (-1 : ℝ) ^ k * (k.factorial : ℝ) * R * y
      = ((-1 : ℝ) ^ k * (k.factorial : ℝ) * R) * (x - y) := by
    ring
  rw [hdiff, abs_mul, abs_signed_multiplier k R hR] at hN
  have hnn : 0 ≤ |x - y| := abs_nonneg _
  have hle : |x - y| ≤ (k.factorial : ℝ) * R * |x - y| :=
    le_mul_of_one_le_left hnn (one_le_factorial_mul k R hR)
  rw [abs_sub_comm y x]
  linarith

end Parisi.PinProducts.Proofs

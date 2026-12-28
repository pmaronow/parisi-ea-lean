module
public import Parisi.Regression.Statements.Approximation

namespace Parisi.Regression.Proofs

private lemma sq_sum_three_le (u v w : ℝ) :
    (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w)]

private lemma sq_mul_le_sq_mul_mul (K b c : ℝ) (hb0 : 0 ≤ b) (hbc : b ≤ c ^ 2) :
    (K * b) ^ 2 ≤ (K * c) ^ 2 * b := by
  have h1 : b ^ 2 ≤ c ^ 2 * b := by
    nlinarith [mul_le_mul_of_nonneg_right hbc hb0]
  have h2 : (K * b) ^ 2 = K ^ 2 * b ^ 2 := by ring
  have h3 : (K * c) ^ 2 * b = K ^ 2 * (c ^ 2 * b) := by ring
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg K)

public theorem RegSquareArithmetic : Parisi.RegSquareArithmeticStatement := by
  unfold Parisi.RegSquareArithmeticStatement
  intro p C ω b hb0 hbC d x y hd0 hd
  have hA : d ^ 2 ≤ (|ω| * |x| + 2 * |y| + (|regH ω| + 2 * |ω|) * regD p * b) ^ 2 :=
    (sq_le_sq₀ hd0 (le_trans hd0 hd)).2 hd
  have hS := sq_sum_three_le (|ω| * |x|) (2 * |y|) ((|regH ω| + 2 * |ω|) * regD p * b)
  have hW := sq_mul_le_sq_mul_mul ((|regH ω| + 2 * |ω|) * regD p) b C.val hb0 hbC
  have e1 : (|ω| * |x|) ^ 2 = ω ^ 2 * x ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
  have e2 : (2 * |y|) ^ 2 = 4 * y ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [e1, e2] at hS
  calc d ^ 2 ≤ _ := hA
    _ ≤ 3 * (ω ^ 2 * x ^ 2 + 4 * y ^ 2 + ((|regH ω| + 2 * |ω|) * regD p * b) ^ 2) := hS
    _ ≤ 3 * (ω ^ 2 * x ^ 2 + 4 * y ^ 2 + ((|regH ω| + 2 * |ω|) * regD p * C.val) ^ 2 * b) := by
      linarith [hW]

end Parisi.Regression.Proofs

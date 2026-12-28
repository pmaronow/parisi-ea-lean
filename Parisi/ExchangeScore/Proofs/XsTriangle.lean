module
public import Parisi.ExchangeScore.Statements.Rows

namespace Parisi.ExchangeScore.Proofs

private theorem xsTriangle_inner_abs (P : ℕ → ℕ → ℝ) (hP : ∀ a b, |P a b| ≤ 4) (b : ℕ) :
    |∑ a ∈ Finset.range b, P a b| ≤ 4 * (b : ℝ) := by
  calc |∑ a ∈ Finset.range b, P a b| ≤ ∑ a ∈ Finset.range b, |P a b| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range b, (4 : ℝ) := Finset.sum_le_sum fun a _ => hP a b
    _ = (b : ℝ) * 4 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 4 * (b : ℝ) := by ring

private theorem xsTriangle_double_abs (n : ℕ) (P : ℕ → ℕ → ℝ) (hP : ∀ a b, |P a b| ≤ 4) :
    |∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, P a b| ≤
      4 * ∑ b ∈ Finset.range n, (b : ℝ) := by
  rw [Finset.mul_sum]
  calc |∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, P a b|
        ≤ ∑ b ∈ Finset.range n, |∑ a ∈ Finset.range b, P a b| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Finset.range n, 4 * (b : ℝ) :=
        Finset.sum_le_sum fun b _ => xsTriangle_inner_abs P hP b

private theorem xsTriangle_column_abs (n : ℕ) (P : ℕ → ℕ → ℝ) (hP : ∀ a b, |P a b| ≤ 4) :
    |(n : ℝ) * ∑ a ∈ Finset.range n, P a n| ≤ 4 * (n : ℝ) ^ 2 := by
  have hX : |∑ a ∈ Finset.range n, P a n| ≤ 4 * (n : ℝ) :=
    xsTriangle_inner_abs P hP n
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc (n : ℝ) * |∑ a ∈ Finset.range n, P a n| ≤ (n : ℝ) * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg n)
    _ = 4 * (n : ℝ) ^ 2 := by ring

private theorem xsTriangle_fresh_abs (n : ℕ) (P : ℕ → ℕ → ℝ) (hP : ∀ a b, |P a b| ≤ 4) :
    |((n + 1).choose 2 : ℝ) * P n (n + 1)| ≤ 4 * ((n + 1).choose 2 : ℝ) := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc ((n + 1).choose 2 : ℝ) * |P n (n + 1)| ≤ ((n + 1).choose 2 : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left (hP n (n + 1)) (Nat.cast_nonneg _)
    _ = 4 * ((n + 1).choose 2 : ℝ) := by ring

public theorem XsTriangle : Parisi.XsTriangleStatement := by
  unfold Parisi.XsTriangleStatement
  intro n P hP hcount
  unfold Parisi.xsPairs
  have hA := xsTriangle_double_abs n P hP
  have hB := xsTriangle_column_abs n P hP
  have hD := xsTriangle_fresh_abs n P hP
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hD' := abs_le.mp hD
  apply abs_le.mpr
  constructor
  · linarith [hA'.1, hB'.2, hD'.1, hcount]
  · linarith [hA'.2, hB'.1, hD'.2, hcount]

end Parisi.ExchangeScore.Proofs

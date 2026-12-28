module
public import Parisi.RetentionIdentity.Statements.Statistics

namespace Parisi.RetentionIdentity.Proofs

open Parisi

private theorem linear_sq_expand {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V)
    (x : V → ℝ) :
    (∑ s, riMark a i s * riLinear a s x ^ 2) =
      ∑ j, ∑ k, ∑ s, riMark a i s * (x j * riBit s j / a) * (x k * riBit s k / a) := by
  have key : ∀ s : Finset V, riMark a i s * riLinear a s x ^ 2 =
      ∑ j, ∑ k, riMark a i s * (x j * riBit s j / a) * (x k * riBit s k / a) := by
    intro s
    unfold riLinear
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

private theorem diag_sum {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (x : V → ℝ) :
    ∑ j : V, ∑ k : V, (if j = k then (1 - a) / a * x j ^ 2 else 0) =
      (1 - a) / a * ∑ j, x j ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp

private theorem product_sum {V : Type} [Fintype V] [DecidableEq V] (x : V → ℝ) :
    ∑ j : V, ∑ k : V, x j * x k = (∑ j, x j) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]

public theorem riSquareStep : Parisi.riSquareStepStatement := by
  unfold Parisi.riSquareStepStatement Parisi.riLinearSquareStatement
  intro hcross V _ _ a ha i x hi
  unfold Parisi.riCrossStatement at hcross
  rw [linear_sq_expand]
  simp only [hcross V a ha i x hi]
  simp only [Finset.sum_add_distrib]
  rw [product_sum, diag_sum]

end Parisi.RetentionIdentity.Proofs

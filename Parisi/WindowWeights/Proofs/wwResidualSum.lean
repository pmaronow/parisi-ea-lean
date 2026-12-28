module
public import Parisi.WindowWeights.Statements.Quadratic

namespace Parisi.WindowWeights.Proofs

open Finset

private lemma sum_sum_abs_mul_eq {V : Type} [Fintype V] (w : V → ℝ) (ε : ℝ) :
    ∑ y : V, ∑ z : V, |w y| * |w z| * ε = (∑ y : V, |w y|) ^ 2 * ε := by
  have hrow : ∀ y : V, ∑ z : V, |w y| * |w z| * ε = (|w y| * ∑ z : V, |w z|) * ε := by
    intro y
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun y _ => hrow y), ← Finset.sum_mul, sq,
    ← Finset.sum_mul]

private lemma abs_double_sum_le {V : Type} [Fintype V] (w : V → ℝ) (R : V → V → ℝ) (ε : ℝ)
    (h : ∀ y z, |R y z| ≤ |w y| * |w z| * ε) :
    |∑ y : V, ∑ z : V, R y z| ≤ ∑ y : V, ∑ z : V, |w y| * |w z| * ε := by
  calc |∑ y : V, ∑ z : V, R y z|
      ≤ ∑ y : V, |∑ z : V, R y z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : V, ∑ z : V, |R y z| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : V, ∑ z : V, |w y| * |w z| * ε :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => h y z

public theorem wwResidualSum : Parisi.wwResidualSumStatement := by
  intro V _ w R ε h
  rw [← sum_sum_abs_mul_eq w ε]
  exact abs_double_sum_le w R ε h

end Parisi.WindowWeights.Proofs

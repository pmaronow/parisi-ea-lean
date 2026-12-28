module
public import Parisi.WindowWeights.Statements.Quadratic

namespace Parisi.WindowWeights.Proofs

private lemma ww_pointwise {V : Type} [DecidableEq V] (w : V → ℝ) (M : V → V → ℝ)
    (m : ℝ) (hM : ∀ y, M y y = 1) (y z : V) :
    w y * w z * (M y z - m) =
      (if y = z then (1 - m) * w y ^ 2 else 0) + Parisi.wwOffDiagonal w M m y z := by
  by_cases h : y = z
  · subst h
    simp [Parisi.wwOffDiagonal, hM]
    ring
  · simp [Parisi.wwOffDiagonal, h]

private lemma ww_row {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ) (M : V → V → ℝ)
    (m : ℝ) (hM : ∀ y, M y y = 1) (y : V) :
    ∑ z, w y * w z * (M y z - m) =
      (1 - m) * w y ^ 2 + ∑ z, Parisi.wwOffDiagonal w M m y z := by
  rw [Finset.sum_congr rfl (fun z _ => ww_pointwise w M m hM y z), Finset.sum_add_distrib,
    Finset.sum_ite_eq]
  simp

public theorem wwDiagonal : Parisi.wwDiagonalStatement := by
  intro V _ _ w M m hM
  rw [Finset.sum_congr rfl (fun y _ => ww_row w M m hM y), Finset.sum_add_distrib,
    Finset.mul_sum]

end Parisi.WindowWeights.Proofs

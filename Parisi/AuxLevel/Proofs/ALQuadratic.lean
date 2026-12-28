module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

private lemma quadratic_sum_nonneg {α : Type} [Fintype α] (v w : α → ℝ) (t : ℝ) :
    0 ≤ t ^ 2 * (∑ x, v x ^ 2) + (2 * t) * (∑ x, v x * w x) + 1 * (∑ x, w x ^ 2) := by
  have h : t ^ 2 * (∑ x, v x ^ 2) + (2 * t) * (∑ x, v x * w x) + 1 * (∑ x, w x ^ 2)
      = ∑ x, (t * v x + w x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h]
  exact Finset.sum_nonneg (fun x _ => sq_nonneg _)

public theorem ALQuadratic : Parisi.ALQuadraticStatement := by
  intro d L v w t
  unfold Parisi.Spatial.sizeSq Parisi.Spatial.ip
  exact quadratic_sum_nonneg v w t

end Parisi.AuxLevel.Proofs

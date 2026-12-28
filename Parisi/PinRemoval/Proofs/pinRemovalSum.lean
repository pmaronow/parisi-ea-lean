module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

private theorem sum_weighted_at (U I : Type) [Fintype U] [Fintype I] (p : U → ℝ) (r : I → ℝ)
    (n : ℕ) (f : (Fin n → U) → ℝ) (c : I → (Fin n → U) → ℝ) (t : Fin n → U) :
    (∑ i, r i * (Parisi.PinRemoval.joint p t * (f t * c i t))) =
      Parisi.PinRemoval.joint p t * (f t * ∑ i, r i * c i t) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

public theorem pinRemovalSum : Parisi.pinRemovalSumStatement := by
  intro U I _ _ p r n f c b hb
  simp only [Parisi.PinRemoval.testSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [sum_weighted_at U I p r n f c t, hb t]

end Parisi.PinRemoval.Proofs

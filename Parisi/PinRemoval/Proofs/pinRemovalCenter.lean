module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

private theorem center_sum_eq {U : Type} [Fintype U] (p g : U → ℝ) :
    ∑ u, (p u * (g u - ∑ v, p v * g v)) * g u
      = (∑ u, p u * g u ^ 2) - (∑ v, p v * g v) ^ 2 := by
  have h1 : ∀ u, (p u * (g u - ∑ v, p v * g v)) * g u
      = p u * g u ^ 2 - (∑ v, p v * g v) * (p u * g u) := fun u => by ring
  rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

public theorem pinRemovalCenter : Parisi.pinRemovalCenterStatement := by
  intro U _ p g hp
  have h : HasDerivAt (fun s => ∑ u, p s u * g u)
      (∑ u, (p 0 u * (g u - av (p 0) g)) * g u) 0 :=
    HasDerivAt.fun_sum (fun u _ => (hp u).mul_const (g u))
  refine h.congr_deriv ?_
  have key := center_sum_eq (p 0) g
  unfold av
  exact key

end Parisi.PinRemoval.Proofs

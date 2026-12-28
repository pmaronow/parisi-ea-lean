module
public import Parisi.Branch.Statements.Limit

namespace Parisi.Branch.Proofs

private theorem mean_nonneg_of_nonneg {V : Type} [Fintype V] (a : V → ℝ)
    (h : ∀ x, 0 ≤ a x) : 0 ≤ Parisi.mean a := by
  unfold Parisi.mean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

public theorem BranchSize : Parisi.BranchSizeStatement := by
  intro D z k
  unfold Parisi.Branch.size
  exact mean_nonneg_of_nonneg _ fun i => norm_nonneg _

end Parisi.Branch.Proofs

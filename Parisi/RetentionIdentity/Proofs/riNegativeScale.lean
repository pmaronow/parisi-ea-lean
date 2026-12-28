module
public import Parisi.RetentionIdentity.Statements.Derivative

namespace Parisi.RetentionIdentity.Proofs

public theorem riNegativeScale : Parisi.riNegativeScaleStatement := by
  unfold Parisi.riNegativeScaleStatement
  intro V _ _ _ a _ f g
  unfold Parisi.Local.distinguished
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with hs
  · ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

end Parisi.RetentionIdentity.Proofs

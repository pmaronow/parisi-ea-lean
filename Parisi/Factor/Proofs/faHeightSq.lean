module
public import Parisi.Factor.Statements.Comparison

namespace Parisi.Factor.Proofs

public theorem faHeightSq : Parisi.faHeightSqStatement := by
  intro V _ n K A v w
  unfold Parisi.Local.sqNorm
  rw [Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.sub_apply, Parisi.faHeight]
  ring

end Parisi.Factor.Proofs

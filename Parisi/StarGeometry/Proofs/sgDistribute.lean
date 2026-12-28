module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

public theorem sgDistribute : Parisi.sgDistributeStatement := by
  unfold Parisi.sgDistributeStatement
  intro d L k σ
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Parisi.sgCoeff, Finset.prod_mul_distrib]

end Parisi.StarGeometry.Proofs

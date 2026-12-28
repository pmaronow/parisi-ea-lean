module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

public theorem sgTensor : Parisi.sgTensorStatement := by
  unfold Parisi.sgTensorStatement
  intro d L m W σ τ
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl ?_
  intro T _
  unfold Parisi.sgWalsh
  rw [Finset.prod_mul_distrib]

end Parisi.StarGeometry.Proofs

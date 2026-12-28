module
public import Parisi.GlobalJensen.Statements.Pointwise

namespace Parisi.GlobalJensen.Proofs

public theorem globalJensenColumn : Parisi.globalJensenColumnStatement := by
  intro V _ _ K hK σ i j r hr
  unfold Parisi.mean
  congr 1
  have hrow : (∑ x, r x) = ∑ x, ∑ y, K x y * Parisi.u σ i j y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (hr x).symm
  rw [hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, hK y, one_mul]

end Parisi.GlobalJensen.Proofs

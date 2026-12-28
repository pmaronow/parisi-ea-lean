module
public import Parisi.WindowWeights.Statements.Quadratic

namespace Parisi.WindowWeights.Proofs

public theorem wwCenter : Parisi.wwCenterStatement := by
  intro V _ w M m hsum
  have h1 : ∑ y, ∑ z, w y * w z * (M y z - m)
      = ∑ y, ∑ z, w y * w z * M y z - ∑ y, ∑ z, w y * w z * m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hrow : ∀ y, ∑ z, w y * w z * m = w y * (∑ z, w z) * m := fun y => by
    rw [Finset.mul_sum, Finset.sum_mul]
  have hconst : ∑ y, ∑ z, w y * w z * m = 0 := by
    rw [Finset.sum_congr rfl (fun y _ => hrow y), ← Finset.sum_mul, ← Finset.sum_mul, hsum]
    simp
  rw [h1, hconst, sub_zero]

end Parisi.WindowWeights.Proofs

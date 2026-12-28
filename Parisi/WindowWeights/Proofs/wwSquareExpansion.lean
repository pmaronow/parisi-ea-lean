module
public import Parisi.WindowWeights.Statements.Expansion

namespace Parisi.WindowWeights.Proofs

public theorem wwSquareExpansion : Parisi.wwSquareExpansionStatement := by
  intro V _ w σ
  simp only [Parisi.weighted, Parisi.wwPairSum]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

end Parisi.WindowWeights.Proofs

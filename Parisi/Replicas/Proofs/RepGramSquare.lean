module
public import Parisi.Replicas.Statements.Observables

namespace Parisi.Replicas.Proofs

public theorem RepGramSquare : Parisi.RepGramSquareStatement := by
  intro n a b
  rw [pow_two, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Parisi.Replicas.Proofs

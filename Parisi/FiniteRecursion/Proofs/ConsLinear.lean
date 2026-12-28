module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

public theorem ConsLinear : Parisi.FiniteRecursion.ConsLinearStatement := by
  unfold Parisi.FiniteRecursion.ConsLinearStatement
  intro r d y z
  unfold Parisi.FiniteRecursion.linear
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]

end Parisi.FiniteRecursion.Proofs

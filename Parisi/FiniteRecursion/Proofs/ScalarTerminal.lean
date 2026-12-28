module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

public theorem ScalarTerminal : Parisi.FiniteRecursion.ScalarTerminalStatement := by
  unfold Parisi.FiniteRecursion.ScalarTerminalStatement
  intro p ν
  funext h
  show Real.log 2 + Paper.parisiPotential (Real.sqrt p.t) ν (1, h) = Real.log (2 * Real.cosh h)
  rw [Paper.parisiPotential_terminal, Real.log_mul two_ne_zero (Real.cosh_pos h).ne']

end Parisi.FiniteRecursion.Proofs

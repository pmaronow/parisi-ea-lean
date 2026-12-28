module
public import Parisi.PinRemoval.Statements.Limit

namespace Parisi.PinRemoval.Proofs

public theorem pinRemovalMarginal : Parisi.pinRemovalMarginalStatement := by
  intro X A _ _ r
  funext x
  simp only [Parisi.PinRemoval.marginal, Parisi.PinRemoval.normed]
  rw [← Fintype.sum_prod_type, Finset.sum_div]

end Parisi.PinRemoval.Proofs

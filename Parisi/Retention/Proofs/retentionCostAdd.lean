module
public import Parisi.Retention.Statements.Selection

namespace Parisi.Retention.Proofs

public theorem retentionCostAdd : Parisi.retentionCostAddStatement := by
  intro X α
  simp only [Parisi.retentionCost, Parisi.Local.distinguished]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.Nonempty
  · simp [hs, mul_add]
  · simp [hs]

end Parisi.Retention.Proofs

module

public import Parisi.Concavity.Statements.Calculus

namespace Parisi.Concavity.Proofs

public theorem CcRateAdapter : Parisi.CcRateAdapterStatement := by
  intro hpath hslope
  unfold Parisi.CcRateStatement
  intro V _ _ h s w u
  have hA := (hpath V h s w).1 u
  rw [hA, Fintype.sum_sum_type]
  simp only [Parisi.ccDirection, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, zero_add]
  unfold Parisi.Local.varianceRate
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [(hslope V h (fun j => (1 - u) * s j + u * w j) e).2]
  ring

end Parisi.Concavity.Proofs

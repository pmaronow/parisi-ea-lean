module
public import Parisi.WeakLaws.Statements.Density

namespace Parisi.WeakLaws.Proofs

open Filter Topology

public theorem wlTransfer : Parisi.wlTransferStatement := by
  unfold Parisi.wlTransferStatement
  intro a b h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, v, hu, hua, hvb⟩ := h (ε / 3) (by positivity)
  have hmid := Metric.tendsto_nhds.mp hu (ε / 3) (by positivity)
  refine hmid.mono fun d hd => ?_
  have h1 := dist_triangle4 (a d) (u d) v b
  have hc := dist_comm (a d) (u d)
  have h2 := hua d
  linarith

end Parisi.WeakLaws.Proofs

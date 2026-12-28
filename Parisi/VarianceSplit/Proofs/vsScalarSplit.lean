module
public import Parisi.VarianceSplit.Statements.Limits

namespace Parisi.VarianceSplit.Proofs

open Filter Topology

private theorem vs_sum_identity (w u : ℝ) :
    (w + 2 * u ^ 2) / 3 - u ^ 2 = (w - u ^ 2) / 3 := by
  ring

private theorem vs_diff_identity (w u : ℝ) :
    w - (w + 2 * u ^ 2) / 3 = 2 * (w - u ^ 2) / 3 := by
  ring

public theorem vsScalarSplit : Parisi.vsScalarSplitStatement := by
  unfold Parisi.vsScalarSplitStatement
  intro a b c u w ha hb hc
  have ha2 : Tendsto (fun d => a d ^ 2) atTop (𝓝 (u ^ 2)) := ha.pow 2
  refine ⟨?_, ?_, ?_⟩
  · exact hb.sub ha2
  · have h := hc.sub ha2
    rw [vs_sum_identity] at h
    exact h
  · have h := hb.sub hc
    rw [vs_diff_identity] at h
    exact h

end Parisi.VarianceSplit.Proofs

namespace Parisi

public theorem vsScalarSplit : Parisi.vsScalarSplitStatement :=
  Parisi.VarianceSplit.Proofs.vsScalarSplit

end Parisi

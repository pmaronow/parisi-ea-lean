module
public import Parisi.Stability.Statements.Limit

namespace Parisi.Stability.Proofs

public theorem stabilityPointwise : Parisi.stabilityPointwiseStatement := by
  intro f g hunif h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hR : (0 : ℝ) < |h| + 1 := by positivity
  have hev := hunif (|h| + 1) (ε / 2) hR (half_pos hε)
  filter_upwards [hev] with n hn
  have hmem : h ∈ Set.Icc (-(|h| + 1)) (|h| + 1) :=
    Set.mem_Icc.mpr ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hn h hmem) (half_lt_self hε)

end Parisi.Stability.Proofs

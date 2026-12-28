module
public import Parisi.UniformLimits.Statements.Selection

namespace Parisi.UniformLimits.Proofs

public theorem uniformLimitsAlong : Parisi.uniformLimitsAlongStatement := by
  unfold Parisi.uniformLimitsAlongStatement
  intro I r b hU y hy
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : ∀ᶠ d in Filter.atTop, ∀ i : I d, |r d i - b| ≤ ε / 2 :=
    hU (ε / 2) (half_pos hε)
  filter_upwards [h2, hy] with d hd hrep
  obtain ⟨i, hi⟩ := hrep
  rw [Real.dist_eq, hi]
  exact lt_of_le_of_lt (hd i) (half_lt_self hε)

end Parisi.UniformLimits.Proofs

module
public import Parisi.WindowTransfer.Statements.Limit

namespace Parisi.WindowTransfer.Proofs

open Filter Topology

public theorem WTComparisonLimit : Parisi.WTComparisonLimitStatement := by
  intro a b S z hb hS hbound
  rw [Metric.tendsto_nhds]
  intro τ hτ
  have hτ3 : 0 < τ / 3 := div_pos hτ (by norm_num)
  obtain ⟨C, hC0, hC⟩ := hbound (τ / 3) hτ3
  have hCS : Tendsto (fun d => C * S d) atTop (𝓝 0) := by
    have h := hS.const_mul C
    rw [mul_zero] at h
    exact h
  have h1 : ∀ᶠ d in atTop, dist (C * S d) 0 < τ / 3 :=
    Metric.tendsto_nhds.mp hCS (τ / 3) hτ3
  have h2 : ∀ᶠ d in atTop, dist (b d) z < τ / 3 :=
    Metric.tendsto_nhds.mp hb (τ / 3) hτ3
  filter_upwards [h1, h2] with d hd1 hd2
  rw [Real.dist_eq, sub_zero] at hd1
  rw [Real.dist_eq] at hd2 ⊢
  have hCSd : C * S d ≤ |C * S d| := le_abs_self _
  have hab : |a d - b d| ≤ τ / 3 + C * S d := hC d
  have htri : |a d - z| ≤ |a d - b d| + |b d - z| := by
    have h := abs_add_le (a d - b d) (b d - z)
    rwa [sub_add_sub_cancel] at h
  linarith

end Parisi.WindowTransfer.Proofs

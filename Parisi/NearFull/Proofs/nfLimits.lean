module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

open Filter Topology

private theorem tendsto_of_abs_lt_radius {x : ℕ → ℝ} {a : ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |x n - a| < r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : ∀ᶠ n in atTop, r n < ε := hr.eventually_lt_const hε
  filter_upwards [h, hlt] with n hn hn'
  rw [Real.dist_eq]
  linarith

public theorem nfLimits : Parisi.nfLimitsStatement := by
  unfold Parisi.nfLimitsStatement Parisi.nfSelected
  intro p D r α s hr hsel hnear
  refine ⟨hsel, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_of_abs_lt_radius hr (hnear.mono fun n hn => by
      unfold Parisi.nfNear at hn
      exact hn.1)
  · exact tendsto_of_abs_lt_radius hr (hnear.mono fun n hn => by
      unfold Parisi.nfNear at hn
      exact hn.2.1)
  · exact tendsto_of_abs_lt_radius hr (hnear.mono fun n hn => by
      unfold Parisi.nfNear at hn
      exact hn.2.2.1)
  · exact tendsto_of_abs_lt_radius hr (hnear.mono fun n hn => by
      unfold Parisi.nfNear at hn
      exact hn.2.2.2.1)
  · exact tendsto_of_abs_lt_radius hr (hnear.mono fun n hn => by
      unfold Parisi.nfNear at hn
      exact hn.2.2.2.2)

end Parisi.NearFull.Proofs

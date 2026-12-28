module
public import Parisi.CavityApproximation.Statements.Continuity
public import Mathlib.Topology.UniformSpace.UniformApproximation

namespace Parisi.CavityApproximation.Proofs

open Filter Topology

private theorem caUniform_tendstoUniformlyOn
    {X : Type} [TopologicalSpace X] (s : Set X) (F : ℕ → X → ℝ) (f : X → ℝ)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hbd : ∀ n, 0 < n → ∀ x ∈ s, |F n x - f x| ≤ r n) :
    TendstoUniformlyOn F f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ n in atTop, dist (r n) 0 < ε := Metric.tendsto_nhds.mp hr ε hε
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0 x hx
  have h1 : |F n x - f x| ≤ r n := hbd n hn0 x hx
  have h2 : |r n| < ε := by
    have := hn
    rw [Real.dist_eq, sub_zero] at this
    exact this
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (h1.trans (le_abs_self _)) h2

public theorem caUniformContinuousLimit : Parisi.caUniformContinuousLimitStatement := by
  intro X _ s F f r hr hF hbd
  have hu : TendstoUniformlyOn F f atTop s :=
    caUniform_tendstoUniformlyOn s F f r hr hbd
  refine hu.continuousOn ?_
  exact ((eventually_gt_atTop 0).mono fun n hn => hF n hn).frequently

end Parisi.CavityApproximation.Proofs

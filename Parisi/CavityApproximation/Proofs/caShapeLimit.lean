module
public import Parisi.CavityApproximation.Statements.Shape

namespace Parisi.CavityApproximation.Proofs

open Filter Topology

public theorem caShapeLimit : Parisi.caShapeLimitStatement := by
  intro f g v hlim hbd
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := Filter.eventually_gt_atTop 0
  constructor
  · intro h
    constructor
    · apply ge_of_tendsto (hlim h)
      filter_upwards [hpos] with n hn
      exact (hbd n hn h).1.1
    · apply le_of_tendsto (hlim h)
      filter_upwards [hpos] with n hn
      exact (hbd n hn h).1.2
  · intro h
    have hneg : Tendsto (fun n => f n (-h)) atTop (𝓝 (g (-h))) := hlim (-h)
    have heq : (fun n => f n (-h)) =ᶠ[atTop] (fun n => f n h) := by
      filter_upwards [hpos] with n hn
      exact (hbd n hn h).2
    exact tendsto_nhds_unique_of_eventuallyEq hneg (hlim h) heq

end Parisi.CavityApproximation.Proofs

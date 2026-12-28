module
public import Parisi.Gauge.Statements.Action
public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaSignChange

namespace Parisi.Gauge.Proofs

public theorem GaugePreserving : Parisi.GaugePreservingStatement := by
  intro V _ _ hchar href σ
  have hc := hchar.2
  rw [href]
  have hfun : Parisi.Local.gaugeNoise σ =
      fun z => SpinGlass.disorderSignChange (Parisi.gaugeSites V) z σ := by
    funext z
    exact (hc σ z).symm
  rw [hfun]
  exact SpinGlass.disorderSignEquiv_measurePreserving (Parisi.gaugeSites V) σ

end Parisi.Gauge.Proofs

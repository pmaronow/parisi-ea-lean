module
public import Parisi.Gauge.Statements.Action
public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaSignChange

namespace Parisi.Gauge.Proofs

open Parisi

private theorem gaugeReflect_gaugeNoise {V : Type} [Fintype V] [DecidableEq V]
    (a z : Noise V) (σ : Spin V) :
    gaugeReflect a (Local.gaugeNoise σ z) = Local.gaugeNoise σ (gaugeReflect a z) := by
  funext j
  simp only [gaugeReflect, Local.gaugeNoise]
  ring

private theorem spinWeight_gaugeNoise {V : Type} [Fintype V] [DecidableEq V]
    {a : Noise V} (hg : gaugeCharacters V) (hd : gaugeDictionary a)
    (σ τ : Spin V) (z : Noise V) :
    Local.spinWeight a (Local.gaugeNoise σ z) τ =
      Local.spinWeight a z (Local.spinProduct σ τ) := by
  unfold gaugeCharacters at hg
  unfold gaugeDictionary at hd
  have hsign := hg.2
  have hw := (hd (Local.gaugeNoise σ z)).2.2 τ
  have hv := (hd z).2.2 (Local.spinProduct σ τ)
  rw [← hw, gaugeReflect_gaugeNoise, ← hsign σ (gaugeReflect a z),
    SpinGlass.monomialGibbsWeight_signChange]
  exact hv

public theorem GaugeEquivariance : Parisi.GaugeEquivarianceStatement := by
  intro V _ _ hg a hd σ τ z
  exact spinWeight_gaugeNoise hg hd σ τ z

end Parisi.Gauge.Proofs

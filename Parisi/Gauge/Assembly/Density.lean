module
public import Parisi.Gauge.Statements.Density
public import Parisi.Gauge.Assembly.Action

public section
namespace Parisi

theorem GaugeDensity_of_reflection (enc : GaugeEncodingStatement)
    (reflections : GaugeReflectionStatement) (reweight : GaugeReweightStatement)
    (single : GaugeMarginalDensityStatement) (pair : GaugeJointDensityStatement)
    (scale : GaugeScaleDensityStatement) : GaugeDensityStatement := by
  intro V _ _ a reg t P hm hn
  apply scale _ P (gaugeMass a t) _ hm
  unfold gaugeNormalized at hn
  rw [← hn]
  change gaugeVolumeEq a t
  cases t with
  | none => exact single V a reg (GaugeReference _)
  | some τ =>
    obtain ⟨inv, emb, mp, vol⟩ := reflections _ a
    exact pair V a (enc V a).2 (GaugeReference _)
      (reweight _ _ _ inv emb mp) (reweight _ _ _ inv emb vol) τ

end Parisi

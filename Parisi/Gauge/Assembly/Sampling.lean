module
public import Parisi.Gauge.Statements.Sampling
public import Parisi.Gauge.Assembly.Action

public section
open MeasureTheory
namespace Parisi

theorem GaugeSampling_of_transport (enc : GaugeEncodingStatement)
    (reflections : GaugeReflectionStatement) (preserve : GaugePreservingStatement)
    (transport : GaugeTransportStatement) (mass : GaugeConstantStatement)
    (weighted : GaugeWeightedStatement) (sums : GaugeSumIdentitiesStatement)
    (bounds : GaugeSampleBoundsStatement) (marg : GaugeMarginalizeStatement) :
    GaugeSamplingStatement := by
  intro V _ _ a reg
  obtain ⟨hc, hd⟩ := enc V a
  obtain ⟨inv, emb, mp, _⟩ := reflections _ a
  have tr := transport V a hc hd (GaugeReference _) inv emb mp
  have bd := bounds V a reg (preserve V hc (GaugeReference _))
  have total := reg.2.2.2
  have sum := marg V a (sums V a total)
  constructor
  · have h := sum (fun _ => 1) (fun τ => bd (some τ) _ (integrable_const _)) (mass V a tr)
    unfold gaugeSampleEq at h
    have unit : gaugeDraw a none (fun _ => 1) = fun _ => 1 := by
      funext z
      simpa only [gaugeDraw, mul_one] using total z
    rw [unit] at h
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using h.symm
  · intro t f hf
    have hp := fun τ => weighted V a tr τ f (bd (some τ) f hf).2
    refine ⟨bd t f hf, ?_⟩
    cases t with
    | none => exact sum f (fun τ => bd (some τ) f hf) hp
    | some τ => exact hp τ

end Parisi

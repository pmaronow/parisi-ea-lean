module
public import Parisi.Gauge.Statements.Density

namespace Parisi.Gauge.Proofs

open MeasureTheory

private theorem gaugeReweight_of_involutive_emb {X : Type} [MeasurableSpace X]
    (μ : Measure X) (R : X → X) (hinv : Function.Involutive R)
    (hemb : MeasurableEmbedding R) (hmp : MeasurePreserving R μ μ) :
    Parisi.gaugeReweight μ R := by
  intro f
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (hemb.measurable hs)]
  have h := hmp.setLIntegral_comp_preimage_emb hemb (f ∘ R) s
  have hfix : ∀ a, (f ∘ R) (R a) = f a := fun a => by
    rw [Function.comp_apply, hinv a]
  simp only [hfix] at h
  exact h

public theorem GaugeReweight : Parisi.GaugeReweightStatement := by
  intro X _ μ R hinv hemb hmp
  exact gaugeReweight_of_involutive_emb μ R hinv hemb hmp

end Parisi.Gauge.Proofs

module
public import Parisi.CascadeMarking.Statements.Coordinates

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory OAI.IsingPerceptron

private lemma markForest_transport {T : Type} [MeasurableSpace T] (r : ℕ) (μ : ℕ → Law T) :
    MeasurePreserving (markForestOfCoords T r) (Parisi.CascadeMarking.coordLaw r μ)
      (markForestLaw T r μ).toMeasure :=
  ⟨measurable_markForestOfCoords T r, markForestOfCoords_law T r μ⟩

private lemma pair_transport {T : Type} [MeasurableSpace T] (r : ℕ) (b : ℕ → ℝ) (μ : ℕ → Law T)
    (P : Parisi.CascadeMarking.Packing r b)
    (hc : MeasurePreserving (Parisi.CascadeMarking.coords r)
      (Parisi.Cascade.markLaw (Parisi.CascadeMarking.cut r μ)).toMeasure
      (Parisi.CascadeMarking.coordLaw r μ)) :
    MeasurePreserving
      (fun p : Parisi.Cascade.Forest r × Parisi.Cascade.Marks r T =>
        (P.tree p.1, markForestOfCoords T r (Parisi.CascadeMarking.coords r p.2)))
      (Parisi.CascadeMarking.source r b μ)
      ((labeledCascadeLaw r b).toMeasure.prod (markForestLaw T r μ).toMeasure) :=
  P.law.prod ((markForest_transport r μ).comp hc)

public theorem JoinAdapter : Parisi.CascadeMarking.JoinAdapterStatement := by
  intro r T _ _ b μ P hc
  have hJ : MeasurePreserving (labeledNoiseJoin T r)
      ((labeledCascadeLaw r b).toMeasure.prod (markForestLaw T r μ).toMeasure)
      (noiseCascadeLaw T r b μ).toMeasure :=
    ⟨measurable_labeledNoiseJoin T r, labeledNoiseJoin_law T r b μ⟩
  exact hJ.comp (pair_transport r b μ P hc)

end Parisi.CascadeMarking.Proofs

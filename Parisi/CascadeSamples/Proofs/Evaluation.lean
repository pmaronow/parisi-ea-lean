module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory

private lemma integrable_of_continuous_compact {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] {g : X → ℝ}
    (hg : Continuous g) : Integrable g μ :=
  BoundedContinuousFunction.integrable μ (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)

public theorem Evaluation : Parisi.CascadeSamples.EvaluationStatement := by
  unfold Parisi.CascadeSamples.EvaluationStatement
  intro r b q hq g hg
  have hI : Integrable g (Parisi.CascadeSamples.drawLaw r b q).toMeasure :=
    integrable_of_continuous_compact _ hg
  have hJ : Integrable (fun σ => g (Parisi.CascadeSamples.readArray q σ))
      (OAI.IsingPerceptron.cascadeReplicaLaw r b) :=
    hI.comp_measurable hq
  refine ⟨hI, hJ, ?_⟩
  exact integral_map hq.aemeasurable hg.measurable.aestronglyMeasurable

end Parisi.CascadeSamples.Proofs

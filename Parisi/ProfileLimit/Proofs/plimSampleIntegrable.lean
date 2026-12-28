module
public import Parisi.ProfileLimit.Statements.Sampling
public import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory

namespace Parisi.ProfileLimit.Proofs

private theorem integrable_of_compact_finite {X : Type} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

public theorem plimSampleIntegrable : Parisi.plimSampleIntegrableStatement := by
  unfold Parisi.plimSampleIntegrableStatement
  intro V _ hB F hF hC
  constructor
  · intro G
    exact integrable_of_compact_finite (replicas G).toMeasure F hF
  · intro P
    exact integrable_of_compact_finite P.toMeasure _ hC

end Parisi.ProfileLimit.Proofs

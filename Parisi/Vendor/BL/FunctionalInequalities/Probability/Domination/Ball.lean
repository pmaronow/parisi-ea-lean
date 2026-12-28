-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Topology

namespace FunctionalInequalities.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem measure_le_smul_of_eventually_closedBall_le (μ m : Measure E)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure m] (C : NNReal)
    (h : ∀ x : E, ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ (closedBall x r) ≤ (C : ENNReal) * m (closedBall x r)) :
    μ ≤ (C : ENNReal) • m := by
  have : IsLocallyFiniteMeasure ((C : ENNReal) • m) := by
    change IsLocallyFiniteMeasure (C • m)
    infer_instance
  apply Measure.le_iff.mpr
  intro s _
  apply (Besicovitch.vitaliFamily μ).measure_le_of_frequently_le
    ((C : ENNReal) • m) Measure.AbsolutelyContinuous.rfl s
  intro x _
  apply (Besicovitch.tendsto_filterAt μ x).frequently
  exact (h x).mono (by intro r hr; simpa using hr) |>.frequently

theorem absolutelyContinuous_of_eventually_closedBall_le (μ m : Measure E)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure m] (C : NNReal)
    (h : ∀ x : E, ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ (closedBall x r) ≤ (C : ENNReal) * m (closedBall x r)) : μ ≪ m :=
  Measure.absolutelyContinuous_of_le_smul (measure_le_smul_of_eventually_closedBall_le μ m C h)

end FunctionalInequalities.Probability

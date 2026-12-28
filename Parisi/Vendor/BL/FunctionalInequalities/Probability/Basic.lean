-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

noncomputable section

open MeasureTheory

namespace FunctionalInequalities.Probability

variable {α : Type*} [MeasurableSpace α]

def ofMeasure (μ : Measure α) [IsProbabilityMeasure μ] : ProbabilityMeasure α :=
  ⟨μ, inferInstance⟩

@[simp]
theorem coe_ofMeasure (μ : Measure α) [IsProbabilityMeasure μ] :
    (ofMeasure μ : Measure α) = μ :=
  rfl

end FunctionalInequalities.Probability

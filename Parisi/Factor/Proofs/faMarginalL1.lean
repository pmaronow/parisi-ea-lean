module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

open MeasureTheory

public theorem faMarginalL1 : Parisi.faMarginalL1Statement := by
  intro V _ _ Q P f B D h1 h2 hf hE hb

  have hEfst := h1.integrable_comp_of_integrable hE

  have hg := (integrable_const (μ := Q.toMeasure) B).add (hEfst.const_mul D)

  have hmeas : AEStronglyMeasurable (f ∘ faX) Q.toMeasure :=
    (hf.comp h2.measurable).aestronglyMeasurable

  have hint : Integrable (f ∘ faX) Q.toMeasure := by
    refine Integrable.mono' hg hmeas ?_
    exact ae_of_all _ fun ω => hb ω.1 (ω.2 0)

  exact (h2.integrable_comp hf.aestronglyMeasurable).mp hint

end Parisi.Factor.Proofs

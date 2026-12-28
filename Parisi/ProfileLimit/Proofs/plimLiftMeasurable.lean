module
public import Parisi.ProfileLimit.Statements.Sampling

namespace Parisi.ProfileLimit.Proofs

open MeasureTheory

private lemma measurable_probMap {X : Type} [MeasurableSpace X] (S : X → X)
    (hS : Measurable S) :
    Measurable (fun G : ProbabilityMeasure X => G.map S) :=
  Measurable.subtype_mk
    (p := fun μ : Measure X => IsProbabilityMeasure μ)
    ((Measure.measurable_map S hS).comp measurable_subtype_coe)

private lemma measurable_sampleMap {X : Type} [MeasurableSpace X] (S : X → X)
    (hS : Measurable S) :
    Measurable (fun σ : ℕ → X => fun i => S (σ i)) :=
  measurable_pi_iff.mpr fun i => hS.comp (measurable_pi_apply i)

public theorem plimLiftMeasurable : Parisi.plimLiftMeasurableStatement := by
  intro X _ S hS
  exact ⟨measurable_probMap S hS, measurable_sampleMap S hS⟩

end Parisi.ProfileLimit.Proofs

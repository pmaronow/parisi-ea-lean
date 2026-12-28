module
public import Parisi.SwapRemainder.Statements.Law

namespace Parisi.SwapRemainder.Proofs

open MeasureTheory

private lemma realMass_measurable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Ω → ProbabilityMeasure X) (hP : Measurable P) {A : Set X} (hA : MeasurableSet A) :
    Measurable fun ω => (P ω).toMeasure.real A := by
  have h1 : Measurable fun ω => (P ω).toMeasure :=
    measurable_subtype_coe.comp hP
  have h2 : Measurable fun ω => (P ω).toMeasure A :=
    (Measure.measurable_coe hA).comp h1
  exact h2.ennreal_toReal

private lemma realMass_nonneg {X : Type} [MeasurableSpace X] (ν : ProbabilityMeasure X)
    (A : Set X) : 0 ≤ ν.toMeasure.real A :=
  measureReal_nonneg

private lemma realMass_le_one {X : Type} [MeasurableSpace X] (ν : ProbabilityMeasure X)
    (A : Set X) : ν.toMeasure.real A ≤ 1 := by
  have : IsProbabilityMeasure ν.toMeasure := ν.prop
  exact measureReal_le_one

public theorem SRKernelAtom : Parisi.SRKernelAtomStatement := by
  unfold Parisi.SRKernelAtomStatement
  intro Ω _ μ _ d L P hP A hA
  have hmeas : Measurable fun ω => (P ω).toMeasure.real A :=
    realMass_measurable P hP hA
  refine ⟨hmeas, ?_, fun ω => realMass_nonneg (P ω) A⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (realMass_nonneg (P ω) A)]
  exact realMass_le_one (P ω) A

end Parisi.SwapRemainder.Proofs

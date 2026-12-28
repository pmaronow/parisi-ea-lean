module
public import Parisi.SpinKernel.Statements.Kernels

namespace Parisi.SpinKernel.Proofs

open MeasureTheory

private lemma measure_eq_sum_singletons {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (s : Set X) :
    μ s = ∑ x ∈ (Set.toFinite s).toFinset, μ {x} := by
  rw [sum_measure_singleton, Set.Finite.coe_toFinset]

private lemma ofReal_singleton_eq {X : Type} [MeasurableSpace X] (μ : Law X) (x : X) :
    ENNReal.ofReal (μ.toMeasure.real {x}) = μ.toMeasure {x} :=
  MeasureTheory.ofReal_measureReal (by finiteness)

private lemma measurable_measure_apply {X Ω : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Ω] (G : Ω → Law X)
    (hG : ∀ x : X, Measurable fun ω => (G ω).toMeasure.real {x}) (s : Set X) :
    Measurable fun ω => (G ω).toMeasure s := by
  have hsingle : ∀ x : X, Measurable fun ω => (G ω).toMeasure {x} := by
    intro x
    have h : (fun ω => (G ω).toMeasure {x}) =
        fun ω => ENNReal.ofReal ((G ω).toMeasure.real {x}) :=
      funext fun ω => (ofReal_singleton_eq (G ω) x).symm
    rw [h]
    exact (hG x).ennreal_ofReal
  have h : (fun ω => (G ω).toMeasure s) =
      fun ω => ∑ x ∈ (Set.toFinite s).toFinset, (G ω).toMeasure {x} :=
    funext fun ω => measure_eq_sum_singletons (G ω).toMeasure s
  rw [h]
  exact Finset.measurable_fun_sum _ fun x _ => hsingle x

public theorem spinKernelLawMeas : Parisi.spinKernelLawMeasStatement := by
  unfold Parisi.spinKernelLawMeasStatement
  intro X Ω _ _ _ _ G hG
  have hmeas : Measurable fun ω => (G ω).toMeasure :=
    Measure.measurable_of_measurable_coe _ fun s _ => measurable_measure_apply G hG s
  have h2 : Measurable fun ω =>
      (⟨(G ω).toMeasure, (G ω).2⟩ : {μ : Measure X // IsProbabilityMeasure μ}) :=
    hmeas.subtype_mk
  exact h2

end Parisi.SpinKernel.Proofs

module
public import Parisi.PoissonWeights.Statements.Normalize

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory

private lemma measurable_indicator_atom {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → Measure X) (hμ : ∀ x, Measurable fun ω => μ ω {x}) (s : Set X) (x : X) :
    Measurable fun ω => s.indicator (fun y => μ ω {y}) x := by
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    exact hμ x
  · simp only [Set.indicator_of_notMem hx]
    exact measurable_const

private lemma measurable_ennreal_tsum_atoms {Ω X : Type} [MeasurableSpace Ω] [Countable X]
    (f : X → Ω → ENNReal) (hf : ∀ x, Measurable (f x)) :
    Measurable fun ω => ∑' x, f x ω := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => hf i

private lemma measurable_measure_apply {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (μ : Ω → Measure X)
    (hμ : ∀ x, Measurable fun ω => μ ω {x}) {s : Set X} (hs : MeasurableSet s) :
    Measurable fun ω => μ ω s := by
  have h : (fun ω => μ ω s) =
      fun ω => ∑' x : X, (fun x => s.indicator (fun y => μ ω {y}) x) x := by
    funext ω
    exact (Measure.tsum_indicator_apply_singleton (μ ω) s hs).symm
  rw [h]
  exact measurable_ennreal_tsum_atoms
    (f := fun x ω => s.indicator (fun y => μ ω {y}) x)
    (fun x => measurable_indicator_atom μ hμ s x)

private lemma measurable_toMeasure_of_atoms {Ω X : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (w : Ω → Law X) (hw : ∀ x, Measurable fun ω => (w ω).toMeasure {x}) :
    Measurable fun ω => (w ω).toMeasure :=
  Measure.measurable_of_measurable_coe _ fun _s hs =>
    measurable_measure_apply (fun ω => (w ω).toMeasure) hw hs

public theorem CountableLaw : Parisi.PoissonWeights.CountableLawStatement := by
  intro Ω X _ _ _ _ w hw
  have h1 : Measurable fun ω => (w ω).toMeasure := measurable_toMeasure_of_atoms w hw
  have h2 : Measurable fun ω => (⟨(w ω).toMeasure, (w ω).2⟩ : Law X) := h1.subtype_mk
  exact h2

end Parisi.PoissonWeights.Proofs

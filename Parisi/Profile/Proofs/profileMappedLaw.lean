module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

open MeasureTheory

private lemma measurable_profileArray_aux {V : Type} [Fintype V] (C : Local.Radius)
    (w : V → ℝ) (hc : Continuous (profileArray C w)) : Measurable (profileArray C w) :=
  hc.measurable

private lemma measurable_pushLaw_aux {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {f : Ω → Ω'} (hf : Measurable f) :
    Measurable (fun ν : ProbabilityMeasure Ω => ν.map f) := by
  refine Measurable.subtype_mk ?_
  exact (Measure.measurable_map f hf).comp measurable_subtype_coe

private lemma measurable_mapped_aux {V : Type} [Fintype V] (C : Local.Radius) (w : V → ℝ)
    (hR : Measurable (replicas (X := Spin V))) (hf : Measurable (profileArray C w)) :
    Measurable (fun G : Law (Spin V) => (replicas G).map (profileArray C w)) :=
  (measurable_pushLaw_aux hf).comp hR

private lemma bind_mapped_aux {V : Type} [Fintype V] (C : Local.Radius) (w : V → ℝ)
    (P : Ensemble V) (hR : Measurable (replicas (X := Spin V)))
    (hf : Measurable (profileArray C w)) :
    P.toMeasure.bind (fun G => ((replicas G).map (profileArray C w)).toMeasure) =
      (profileSample P).map (profileArray C w) := by
  have hRm : Measurable (fun G : Law (Spin V) => (replicas G).toMeasure) :=
    measurable_subtype_coe.comp hR
  have hmapf : Measurable (fun ν : Measure (ℕ → Spin V) => ν.map (profileArray C w)) :=
    Measure.measurable_map _ hf
  calc P.toMeasure.bind (fun G => ((replicas G).map (profileArray C w)).toMeasure)
      = Measure.join (Measure.map (fun G => (replicas G).toMeasure.map (profileArray C w))
          P.toMeasure) := rfl
    _ = Measure.join (Measure.map (fun ν => ν.map (profileArray C w))
          (Measure.map (fun G => (replicas G).toMeasure) P.toMeasure)) := by
        rw [Measure.map_map hmapf hRm]
        rfl
    _ = Measure.map (profileArray C w)
          (Measure.join (Measure.map (fun G => (replicas G).toMeasure) P.toMeasure)) :=
        Measure.join_map_map hf _
    _ = (profileSample P).map (profileArray C w) := rfl

public theorem profileMappedLaw : Parisi.profileMappedLawStatement := by
  intro V _ C P w hR hc
  have hf : Measurable (profileArray C w) := measurable_profileArray_aux C w hc
  exact ⟨measurable_mapped_aux C w hR hf, bind_mapped_aux C w P hR hf⟩

end Parisi.Profile.Proofs

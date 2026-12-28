module
public import Parisi.AuxKernel.Statements.Adapters

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Spatial Parisi.Cascade

section Push

variable {I J X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem push_reindex_aux (ν : Measure X) [IsProbabilityMeasure ν] (g : X → Y)
    (hg : Measurable g) (e : I ≃ J) :
    MeasurePreserving (fun w : I → X => fun v : J => g (w (e.symm v)))
      (Measure.infinitePi fun _ : I => ν) (Measure.infinitePi fun _ : J => ν.map g) := by
  have hP : Measurable (fun w : I → X => fun i : I => g (w i)) :=
    Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  have hR : Measurable (fun u : I → Y => fun v : J => u (e.symm v)) :=
    Measurable.of_eval fun v => measurable_pi_apply _
  have h1 : (Measure.infinitePi fun _ : I => ν).map (fun w : I → X => fun i : I => g (w i)) =
      Measure.infinitePi fun _ : I => ν.map g :=
    Measure.infinitePi_map_pi (μ := fun _ : I => ν) (f := fun _ : I => g) (fun _ : I => hg)
  have h2 : (Measure.infinitePi fun _ : I => ν.map g).map
      (fun u : I → Y => fun v : J => u (e.symm v)) =
      Measure.infinitePi fun _ : J => ν.map g :=
    Measure.map_infinitePi_infinitePi_of_inj (Ω := fun _ : I => Y)
      (P := fun _ : I => ν.map g) (f := e.symm) e.symm.injective
  refine ⟨hR.comp hP, ?_⟩
  change (Measure.infinitePi fun _ : I => ν).map
    ((fun u : I → Y => fun v : J => u (e.symm v)) ∘ (fun w : I → X => fun i : I => g (w i))) = _
  rw [← Measure.map_map hR hP, h1, h2]

end Push

theorem flatten_marks_aux (d : Dim) (L : Side) :
    (akMarksLaw d L).toMeasure.map
        (fun z : AKMarks d L => fun k : AKChildIndex (depth d) => z k.1 k.2) =
      Measure.infinitePi fun _ : AKChildIndex (depth d) => (iid (Torus d L)).toMeasure :=
  Measure.infinitePi_map_piCurry_symm
    (X := fun (_ : Fin (depth d)) (_ : Branches _) => Vec d L)
    (fun (_ : Fin (depth d)) (_ : Branches _) => (iid (Torus d L)).toMeasure)

theorem flatten_measurable_aux (d : Dim) (L : Side) :
    Measurable (fun z : AKMarks d L => fun k : AKChildIndex (depth d) => z k.1 k.2) :=
  Measurable.of_eval fun k => (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)

public theorem AKSend : Parisi.AKSendStatement := by
  unfold Parisi.AKSendStatement
  intro d L a hmeas e
  have hFmp : MeasurePreserving
      (fun z : AKMarks d L => fun k : AKChildIndex (depth d) => z k.1 k.2)
      (akMarksLaw d L).toMeasure
      (Measure.infinitePi fun _ : AKChildIndex (depth d) => (iid (Torus d L)).toMeasure) :=
    ⟨flatten_measurable_aux d L, flatten_marks_aux d L⟩
  have hA := push_reindex_aux (iid (Torus d L)).toMeasure (akStep a) hmeas e
  exact hA.comp hFmp

end Parisi.AuxKernel.Proofs

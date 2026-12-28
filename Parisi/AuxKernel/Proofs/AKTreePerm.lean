module
public import Parisi.AuxKernel.Statements.Transport

namespace Parisi.AuxKernel.Proofs

open MeasureTheory
open Parisi Parisi.Cascade Parisi.Spatial

private theorem pull_single {ι X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (g : X → X) (hg : Measurable g) (hν : ν.map g = ν) :
    (Measure.infinitePi fun _ : ι => ν).map (fun y i => g (y i)) =
      Measure.infinitePi fun _ : ι => ν := by
  have h : (Measure.infinitePi fun _ : ι => ν).map (fun y i => g (y i)) =
      Measure.infinitePi fun _ : ι => ν.map g :=
    Measure.infinitePi_map_pi (μ := fun _ : ι => ν) (f := fun (_ : ι) => g) (fun _ => hg)
  rw [h, hν]

private theorem marks_pull {r : ℕ} {T : Type} [MeasurableSpace T] (ν : Fin r → Law T)
    (g : T → T) (hg : Measurable g) (hν : ∀ i, (ν i).toMeasure.map g = (ν i).toMeasure) :
    (Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure).map
      (fun z i β => g (z i β)) =
    Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure := by
  have hΦ : ∀ (i : Fin r),
      Measurable (fun (y : Branches (i.val + 1) → T) (β : Branches (i.val + 1)) => g (y β)) :=
    fun i => measurable_pi_iff.mpr (fun β => hg.comp (measurable_pi_apply β))
  have h1 : ∀ i : Fin r,
      (Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure).map
        (fun y β => g (y β)) =
      Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure :=
    fun i => pull_single (ι := Branches (i.val + 1)) (ν i).toMeasure g hg (hν i)
  have h : (Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure).map
      (fun z i β => g (z i β)) =
    Measure.infinitePi fun i : Fin r =>
      (Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure).map
        (fun (y : Branches (i.val + 1) → T) (β : Branches (i.val + 1)) => g (y β)) :=
    Measure.infinitePi_map_pi
      (μ := fun i : Fin r => Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure)
      (f := fun (i : Fin r) (y : Branches (i.val + 1) → T) (β : Branches (i.val + 1)) => g (y β))
      hΦ
  rw [h]
  congr 1
  funext i
  exact h1 i

public theorem AKTreePerm : Parisi.AKTreePermStatement := by
  intro d L π hπ
  have hg : Measurable (fun z : Vec d L => z ∘ π) := hπ.measurable
  have hν : ∀ i : Fin (depth d),
      ((fun _ : Fin (depth d) => iid (Torus d L)) i).toMeasure.map (fun z : Vec d L => z ∘ π) =
        ((fun _ : Fin (depth d) => iid (Torus d L)) i).toMeasure :=
    fun _ => hπ.map_eq
  have hmark := marks_pull (fun _ : Fin (depth d) => iid (Torus d L))
    (fun z : Vec d L => z ∘ π) hg hν
  have hmeas : Measurable (fun z : Marks (depth d) (Vec d L) => fun i β => (z i β) ∘ π) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun β =>
      hg.comp ((measurable_pi_apply β).comp (measurable_pi_apply i))))
  have hMP : MeasurePreserving (fun z : Marks (depth d) (Vec d L) => fun i β => (z i β) ∘ π)
      (markLaw (fun _ : Fin (depth d) => iid (Torus d L))).toMeasure
      (markLaw (fun _ : Fin (depth d) => iid (Torus d L))).toMeasure := by
    refine ⟨hmeas, ?_⟩
    show (Measure.infinitePi fun i : Fin (depth d) =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (iid (Torus d L)).toMeasure).map
        (fun z i β => (z i β) ∘ π) = _
    exact hmark
  have hP : MeasurePreserving
      (Prod.map id (fun z : Marks (depth d) (Vec d L) => fun i β => (z i β) ∘ π))
      (treeLaw d L) (treeLaw d L) := by
    unfold treeLaw markedLaw
    exact MeasurePreserving.prod ⟨measurable_id, Measure.map_id⟩ hMP
  exact hP

end Parisi.AuxKernel.Proofs

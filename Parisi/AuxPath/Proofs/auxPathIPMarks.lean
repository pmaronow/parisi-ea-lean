module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open MeasureTheory OAI.IsingPerceptron
open Parisi.AuxPath.IP

private lemma marks_law_of_bijective (n : ℕ) (A : Type) [MeasurableSpace A]
    (μ : Parisi.Law A)
    (hv : Function.Bijective (fun p : (Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1)) =>
      vertex n p.1 p.2)) :
    MeasurePreserving (fun g : ForestVertex n → A =>
      (fun i α => g (vertex n i α) : Parisi.Cascade.Marks n A))
      (Measure.infinitePi fun _ : ForestVertex n => μ.toMeasure)
      (Measure.infinitePi fun i : Fin n =>
        Measure.infinitePi fun _ : Parisi.Cascade.Branches (i.val + 1) => μ.toMeasure) := by
  let e : (Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1)) ≃ ForestVertex n :=
    Equiv.ofBijective (fun p : (Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1)) =>
      vertex n p.1 p.2) hv
  have hA : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1) => A)
        e.symm)
      (Measure.infinitePi fun _ : ForestVertex n => μ.toMeasure)
      (Measure.infinitePi fun _ : (Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1)) =>
        μ.toMeasure) :=
    ⟨(MeasurableEquiv.piCongrLeft _ e.symm).measurable,
      Measure.infinitePi_map_piCongrLeft
        (fun _ : (Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1)) => μ.toMeasure) e.symm⟩
  have hB : MeasurePreserving
      (MeasurableEquiv.piCurry
        (fun (i : Fin n) (_ : Parisi.Cascade.Branches (i.val + 1)) => A))
      (Measure.infinitePi fun _ : (Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1)) =>
        μ.toMeasure)
      (Measure.infinitePi fun i : Fin n =>
        Measure.infinitePi fun _ : Parisi.Cascade.Branches (i.val + 1) => μ.toMeasure) :=
    ⟨(MeasurableEquiv.piCurry _).measurable,
      Measure.infinitePi_map_piCurry (fun _ _ => μ.toMeasure)⟩
  have hfun : (⇑(MeasurableEquiv.piCurry
        (fun (i : Fin n) (_ : Parisi.Cascade.Branches (i.val + 1)) => A)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1) => A)
        e.symm)) =
      (fun g : ForestVertex n → A =>
        (fun i α => g (vertex n i α) : Parisi.Cascade.Marks n A)) := by
    funext g i α
    have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Σ i : Fin n,
        Parisi.Cascade.Branches (i.val + 1) => A) (e := e.symm) (f := g) (a := e ⟨i, α⟩)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hC := hB.comp hA
  rw [hfun] at hC
  exact hC

public theorem auxPathIPMarks : Parisi.auxPathIPMarksStatement := by
  intro hv n A _ μ
  exact marks_law_of_bijective n A μ (hv n)

end Parisi.AuxPath.Proofs

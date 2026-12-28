module
public import Parisi.AuxKernel.Statements.Forest

namespace Parisi.AuxKernel.Proofs

@[expose] public section
noncomputable section
open MeasureTheory
open Parisi.Cascade

private def curryA (r : ℕ) :
    (ℕ × (ℕ × Parisi.AKParent r) → Cloud) → (ℕ → ℕ × Parisi.AKParent r → Cloud) :=
  fun z j kq => z (j, kq)

private def curryB (r : ℕ) :
    (ℕ → ℕ × Parisi.AKParent r → Cloud) → (ℕ → ℕ → Parisi.AKParent r → Cloud) :=
  fun g j k q => g j (k, q)

private def curryC (r : ℕ) :
    (ℕ → ℕ → Parisi.AKParent r → Cloud) → (ℕ → ℕ → Forest r) :=
  fun h j k => (MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Branches i.val) => Cloud)) (h j k)

private lemma curryA_measurable (r : ℕ) : Measurable (curryA r) := by
  unfold curryA
  fun_prop

private lemma curryB_measurable (r : ℕ) : Measurable (curryB r) := by
  unfold curryB
  fun_prop

private lemma piCurry_measurable (r : ℕ) :
    Measurable (MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Branches i.val) => Cloud)) :=
  (MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Branches i.val) => Cloud)).measurable

private lemma curryC_measurable (r : ℕ) : Measurable (curryC r) := by
  unfold curryC
  have hPC := piCurry_measurable r
  fun_prop

private lemma stepA (r : ℕ) (m : Fin r → ℝ) :
    Measure.map (curryA r)
      (Measure.infinitePi fun p : ℕ × (ℕ × Parisi.AKParent r) =>
        (arrivals (m p.2.2.1)).toMeasure) =
    Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun kq : ℕ × Parisi.AKParent r =>
      (arrivals (m kq.2.1)).toMeasure :=
  Measure.infinitePi_map_curry (fun (_ : ℕ) (kq : ℕ × Parisi.AKParent r) =>
    (arrivals (m kq.2.1)).toMeasure)

private lemma stepB (r : ℕ) (m : Fin r → ℝ) :
    Measure.map (curryB r)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun kq : ℕ × Parisi.AKParent r =>
        (arrivals (m kq.2.1)).toMeasure) =
    Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
      Measure.infinitePi fun q : Parisi.AKParent r => (arrivals (m q.1)).toMeasure := by
  refine (Measure.infinitePi_map_pi
    (fun _ : ℕ => Measure.infinitePi fun kq : ℕ × Parisi.AKParent r =>
      (arrivals (m kq.2.1)).toMeasure)
    (f := fun (_ : ℕ) (x : ℕ × Parisi.AKParent r → Cloud) =>
      fun (k : ℕ) (q : Parisi.AKParent r) => x (k, q))
    (fun _ => by fun_prop)).trans ?_
  congr 1
  funext j
  exact Measure.infinitePi_map_curry
    (fun (_ : ℕ) (q : Parisi.AKParent r) => (arrivals (m q.1)).toMeasure)

private lemma stepC (r : ℕ) (m : Fin r → ℝ) :
    Measure.map (curryC r)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
        Measure.infinitePi fun q : Parisi.AKParent r => (arrivals (m q.1)).toMeasure) =
    Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
      Measure.infinitePi fun i : Fin r => Measure.infinitePi fun _ : Branches i.val =>
        (arrivals (m i)).toMeasure := by
  refine (Measure.infinitePi_map_pi
    (fun _ : ℕ => Measure.infinitePi fun k : ℕ =>
      Measure.infinitePi fun q : Parisi.AKParent r => (arrivals (m q.1)).toMeasure)
    (f := fun (_ : ℕ) (x : ℕ → Parisi.AKParent r → Cloud) =>
      fun (k : ℕ) =>
        (MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Branches i.val) => Cloud)) (x k))
    (fun _ => by
      have hPC := piCurry_measurable r
      fun_prop)).trans ?_
  congr 1
  funext j
  refine (Measure.infinitePi_map_pi
    (fun _ : ℕ => Measure.infinitePi fun q : Parisi.AKParent r =>
      (arrivals (m q.1)).toMeasure)
    (f := fun (_ : ℕ) (x : Parisi.AKParent r → Cloud) =>
      (MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Branches i.val) => Cloud)) x)
    (fun _ => piCurry_measurable r)).trans ?_
  congr 1
  funext k
  exact Measure.infinitePi_map_piCurry
    (fun (i : Fin r) (_ : Branches i.val) => (arrivals (m i)).toMeasure)

public theorem AKCurry : Parisi.AKCurryStatement := by
  intro r m
  have hA := curryA_measurable r
  have hB := curryB_measurable r
  have hC := curryC_measurable r
  refine ⟨hC.comp (hB.comp hA), ?_⟩
  have hmap :
      Measure.map (fun z : ℕ × (ℕ × Parisi.AKParent r) → Cloud =>
          fun (j k : ℕ) (i : Fin r) (β : Branches i.val) => z (j, k, ⟨i, β⟩))
        (Measure.infinitePi fun p : ℕ × (ℕ × Parisi.AKParent r) =>
          (arrivals (m p.2.2.1)).toMeasure) =
      Measure.map (curryC r) (Measure.map (curryB r) (Measure.map (curryA r)
        (Measure.infinitePi fun p : ℕ × (ℕ × Parisi.AKParent r) =>
          (arrivals (m p.2.2.1)).toMeasure))) :=
    ((congrArg (Measure.map (curryC r)) (Measure.map_map hB hA)).trans
      (Measure.map_map hC (hB.comp hA))).symm
  refine hmap.trans ?_
  rw [stepA r m, stepB r m, stepC r m]
  rfl

end
end

end Parisi.AuxKernel.Proofs

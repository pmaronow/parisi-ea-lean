module
public import Parisi.AuxKernel.Statements.Forest

namespace Parisi.AuxKernel.Proofs

open MeasureTheory Parisi.Cascade

private noncomputable abbrev akTailPi (r : ℕ) (m : Fin (r + 1) → ℝ) :
    Measure (∀ j : Fin r, Branches (j.val + 1) → Cloud) :=
  Measure.pi fun j : Fin r =>
    Measure.infinitePi fun _ : Branches (j.val + 1) => (arrivals (m j.succ)).toMeasure

private instance akTailPi_sfinite (r : ℕ) (m : Fin (r + 1) → ℝ) :
    SFinite (akTailPi r m) :=
  inferInstance

private theorem akRoot_pi_split (r : ℕ) (m : Fin (r + 1) → ℝ) :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun i : Fin (r + 1) => Branches i.val → Cloud) 0)
      (Measure.pi fun i : Fin (r + 1) =>
        Measure.infinitePi fun _ : Branches i.val => (arrivals (m i)).toMeasure)
      ((Measure.infinitePi fun _ : Branches (0 : Fin (r + 1)).val =>
          (arrivals (m 0)).toMeasure).prod (akTailPi r m)) :=
  measurePreserving_piFinSuccAbove
    (α := fun i : Fin (r + 1) => Branches i.val → Cloud)
    (fun i : Fin (r + 1) => Measure.infinitePi fun _ : Branches i.val => (arrivals (m i)).toMeasure) 0

private theorem akTail_toMeasure_eq (r : ℕ) (m : Fin (r + 1) → ℝ) :
    (akTailLaw (Fin.tail m)).toMeasure = akTailPi r m :=
  Measure.infinitePi_eq_pi (μ := fun j : Fin r =>
    Measure.infinitePi fun _ : Branches (j.val + 1) => (arrivals (m j.succ)).toMeasure)

private theorem akForest_toMeasure_eq (r : ℕ) (m : Fin (r + 1) → ℝ) :
    (forestLaw m).toMeasure =
      Measure.pi fun i : Fin (r + 1) =>
        Measure.infinitePi fun _ : Branches i.val => (arrivals (m i)).toMeasure :=
  Measure.infinitePi_eq_pi (μ := fun i : Fin (r + 1) =>
    Measure.infinitePi fun _ : Branches i.val => (arrivals (m i)).toMeasure)

private theorem akRoot_coord (r : ℕ) (m : Fin (r + 1) → ℝ) :
    MeasurePreserving (Function.eval (show Branches (0 : Fin (r + 1)).val from fun _ => 0))
      (Measure.infinitePi fun _ : Branches (0 : Fin (r + 1)).val =>
        (arrivals (m 0)).toMeasure)
      (arrivals (m 0)).toMeasure :=
  measurePreserving_eval_infinitePi
    (μ := fun _ : Branches (0 : Fin (r + 1)).val => (arrivals (m 0)).toMeasure)
    (i := show Branches (0 : Fin (r + 1)).val from fun _ => 0)

public theorem AKRoot : Parisi.AKRootStatement := by
  unfold Parisi.AKRootStatement
  intro r m
  have hS := akRoot_pi_split r m
  have hE : MeasurePreserving
      (Prod.map (Function.eval (show Branches (0 : Fin (r + 1)).val from fun _ => 0)) id)
      ((Measure.infinitePi fun _ : Branches (0 : Fin (r + 1)).val =>
          (arrivals (m 0)).toMeasure).prod (akTailPi r m))
      ((arrivals (m 0)).toMeasure.prod (akTailPi r m)) :=
    (akRoot_coord r m).prod (MeasurePreserving.id (akTailPi r m))
  rw [akForest_toMeasure_eq r m, akTail_toMeasure_eq r m]
  exact hE.comp hS

end Parisi.AuxKernel.Proofs

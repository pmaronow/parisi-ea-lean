module
public import Parisi.AuxPath.Statements.Density

@[expose] public section
noncomputable section
open MeasureTheory
open Parisi.Spatial

namespace Parisi.AuxPath.Proofs

private theorem consEq_piFinSuccAbove (d : Dim) (L : Side) (j : ℕ) :
    (fun p : Vec d L × Hist d L j => (Fin.cons p.1 p.2 : Hist d L (j + 1))) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => Vec d L) 0).symm := by
  funext p
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

public theorem auxPathCons : Parisi.auxPathConsStatement := by
  intro d L j
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (j + 1) => (iid (Torus d L)).toMeasure) 0).symm
  rw [consEq_piFinSuccAbove d L j]
  exact h

end Parisi.AuxPath.Proofs

module
public import Parisi.PinRemoval.Statements.Marks

namespace Parisi.PinRemoval.Proofs

open MeasureTheory Parisi Parisi.PinRemoval Parisi.Spatial Parisi.Cascade

private abbrev flatCurry (d : Dim) (L : Side) :
    (Marks (depth d) (Vec d L)) ≃ᵐ (Node d → Vec d L) :=
  (MeasurableEquiv.piCurry
    (κ := fun i : Fin (depth d) => Branches (i.val + 1))
    (fun (i : Fin (depth d)) (_ : Branches (i.val + 1)) => Vec d L)).symm

private theorem flat_eq_curry (d : Dim) (L : Side) :
    (flat (d := d) (L := L)) = ⇑(flatCurry d L) := rfl

private theorem flat_measurable (d : Dim) (L : Side) : Measurable (flat (d := d) (L := L)) := by
  rw [flat_eq_curry]
  exact (flatCurry d L).measurable

private theorem marks_eq (d : Dim) (L : Side) :
    (marks d L).toMeasure =
      Measure.infinitePi fun i : Fin (depth d) =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (iid (Torus d L)).toMeasure := rfl

private theorem marks_map_flat (d : Dim) (L : Side) :
    (marks d L).toMeasure.map flat =
      Measure.infinitePi (fun _ : Node d => (iid (Torus d L)).toMeasure) := by
  rw [marks_eq, flat_eq_curry]
  exact Measure.infinitePi_map_piCurry_symm (fun _ _ => (iid (Torus d L)).toMeasure)

public theorem pinRemovalFlatten : Parisi.pinRemovalFlattenStatement := by
  intro d L
  exact ⟨flat_measurable d L, marks_map_flat d L⟩

end Parisi.PinRemoval.Proofs

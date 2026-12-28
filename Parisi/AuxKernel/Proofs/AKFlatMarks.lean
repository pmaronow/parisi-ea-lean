module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory

private theorem iid_toMeasure_eq (I : Type) :
    (Parisi.iid I).toMeasure = Measure.infinitePi fun _ : I => gaussianReal 0 1 :=
  rfl

private theorem akMarksLaw_toMeasure_eq (d : Parisi.Dim) (L : Parisi.Side) :
    (Parisi.akMarksLaw d L).toMeasure =
      Measure.infinitePi fun i : Fin (Parisi.Spatial.depth d) =>
        Measure.infinitePi fun _ : Parisi.Cascade.Branches (i.val + 1) =>
          (Parisi.iid (Parisi.Torus d L)).toMeasure :=
  rfl

private theorem marks_map_regroup (d : Parisi.Dim) (L : Parisi.Side) :
    (Parisi.akMarksLaw d L).toMeasure.map
        (MeasurableEquiv.piCurry fun (i : Fin (Parisi.Spatial.depth d))
          (_ : Parisi.Cascade.Branches (i.val + 1)) => Parisi.Spatial.Vec d L).symm =
      Measure.infinitePi fun _ : Parisi.AKVertex d =>
        (Parisi.iid (Parisi.Torus d L)).toMeasure := by
  rw [akMarksLaw_toMeasure_eq]
  exact Measure.infinitePi_map_piCurry_symm
    (fun (i : Fin (Parisi.Spatial.depth d)) (_ : Parisi.Cascade.Branches (i.val + 1)) =>
      (Parisi.iid (Parisi.Torus d L)).toMeasure)

private theorem vertex_map_flatten (d : Parisi.Dim) (L : Parisi.Side) :
    (Measure.infinitePi fun _ : Parisi.AKVertex d =>
        (Parisi.iid (Parisi.Torus d L)).toMeasure).map
        (MeasurableEquiv.curry (Parisi.AKVertex d) (Parisi.Torus d L) ℝ).symm =
      (Parisi.iid (Parisi.AKVertex d × Parisi.Torus d L)).toMeasure := by
  simp only [iid_toMeasure_eq]
  exact Measure.infinitePi_map_curry_symm (fun _ _ => gaussianReal 0 1)

private theorem akFlat_measurePreserving (d : Parisi.Dim) (L : Parisi.Side) :
    MeasurePreserving (Parisi.akFlat (d := d) (L := L))
      (Parisi.akMarksLaw d L).toMeasure
      (Parisi.iid (Parisi.AKVertex d × Parisi.Torus d L)).toMeasure := by
  have hflat : (Parisi.akFlat (d := d) (L := L)) =
      (MeasurableEquiv.curry (Parisi.AKVertex d) (Parisi.Torus d L) ℝ).symm ∘
        (MeasurableEquiv.piCurry fun (i : Fin (Parisi.Spatial.depth d))
          (_ : Parisi.Cascade.Branches (i.val + 1)) => Parisi.Spatial.Vec d L).symm :=
    rfl
  have hcurry : Measurable
      ((MeasurableEquiv.curry (Parisi.AKVertex d) (Parisi.Torus d L) ℝ).symm) :=
    (MeasurableEquiv.curry (Parisi.AKVertex d) (Parisi.Torus d L) ℝ).symm.measurable
  have hpi : Measurable
      ((MeasurableEquiv.piCurry fun (i : Fin (Parisi.Spatial.depth d))
        (_ : Parisi.Cascade.Branches (i.val + 1)) => Parisi.Spatial.Vec d L).symm) :=
    (MeasurableEquiv.piCurry fun (i : Fin (Parisi.Spatial.depth d))
      (_ : Parisi.Cascade.Branches (i.val + 1)) => Parisi.Spatial.Vec d L).symm.measurable
  refine ⟨?_, ?_⟩
  · rw [hflat]
    exact hcurry.comp hpi
  · rw [hflat, ← Measure.map_map hcurry hpi, marks_map_regroup, vertex_map_flatten]

public theorem AKFlatMarks : Parisi.AKFlatMarksStatement := by
  intro d L
  exact akFlat_measurePreserving d L

end Parisi.AuxKernel.Proofs

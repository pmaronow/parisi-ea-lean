module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory

private theorem iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi fun _ : I => gaussianReal 0 1 := by
  rw [← Measure.infinitePi_eq_pi]
  rfl

private theorem pathCurry_measurePreserving (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ)
      (Measure.pi fun _ : ι × κ => gaussianReal 0 1)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1) := by
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (mX := inferInstance)
    (fun (_ : ι) (_ : κ) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

public theorem auxPathSplit : Parisi.auxPathSplitStatement := by
  intro d L
  have hsplit := measurePreserving_sumPiEquivProdPi
    (X := fun _ : Parisi.Spatial.Inputs d L => ℝ) (fun _ => gaussianReal 0 1)
  have hcurv := pathCurry_measurePreserving (Fin (Parisi.Spatial.depth d)) (Torus d L)
  have hbase : Parisi.AuxPath.baseLaw d L (Parisi.Spatial.depth d) =
      Measure.pi fun _ : Fin (Parisi.Spatial.depth d) =>
        Measure.pi fun _ : Torus d L => gaussianReal 0 1 := by
    unfold Parisi.AuxPath.baseLaw
    simp only [iid_toMeasure_eq_pi]
  have hI : (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure =
      Measure.pi fun _ : Parisi.Spatial.Inputs d L => gaussianReal 0 1 :=
    iid_toMeasure_eq_pi _
  have hF : (Parisi.iid (Parisi.Features (Torus d L))).toMeasure =
      Measure.pi fun _ : Parisi.Features (Torus d L) => gaussianReal 0 1 :=
    iid_toMeasure_eq_pi _
  have key := ((MeasurePreserving.id _).prod hcurv).comp hsplit
  rw [hI, hF, hbase]
  exact key

end Parisi.AuxPath.Proofs

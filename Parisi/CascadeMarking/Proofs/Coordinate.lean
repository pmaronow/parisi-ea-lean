module
public import Parisi.CascadeMarking.Statements.Coordinates

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory Parisi.Cascade OAI.IsingPerceptron Parisi.CascadeMarking

public theorem Coordinate : Parisi.CascadeMarking.CoordinateStatement := by
  intro r T inst μ hinj hdepth

  have hmark : (markLaw (cut r μ)).toMeasure =
      Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (μ i.val).toMeasure :=
    rfl
  have hflat : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Branches (i.val + 1)) => T)).symm
      (markLaw (cut r μ)).toMeasure
      (Measure.infinitePi fun w : Slot r => (μ w.1.val).toMeasure) := by
    refine ⟨(MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Branches (i.val + 1)) => T)).symm.measurable,
      ?_⟩
    rw [hmark]
    exact Measure.infinitePi_map_piCurry_symm
      (fun (i : Fin r) (_ : Branches (i.val + 1)) => (μ i.val).toMeasure)

  have hpre : MeasurePreserving (fun g : Slot r → T => fun v : ForestVertex r => g (slot r v))
      (Measure.infinitePi fun w : Slot r => (μ w.1.val).toMeasure)
      (coordLaw r μ) := by
    refine ⟨Measurable.of_eval (fun v => measurable_pi_apply _), ?_⟩
    rw [Measure.map_infinitePi_infinitePi_of_inj hinj]
    unfold coordLaw
    congr 1
    funext v
    rw [hdepth v]

  exact hpre.comp hflat

end Parisi.CascadeMarking.Proofs

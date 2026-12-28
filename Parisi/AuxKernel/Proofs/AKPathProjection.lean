module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory

private theorem pick_map (D : ℕ) (V : Type) [MeasurableSpace V]
    (c : (i : Fin D) → Parisi.Cascade.Branches (i.val + 1))
    (ν : Measure V) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun i : Fin D =>
        Measure.infinitePi fun _ : Parisi.Cascade.Branches (i.val + 1) => ν).map
      (fun z : Parisi.Cascade.Marks D V => fun i : Fin D => z i (c i)) =
      Measure.infinitePi fun _ : Fin D => ν := by
  have h := Measure.infinitePi_map_pi
    (fun i : Fin D => Measure.infinitePi fun _ : Parisi.Cascade.Branches (i.val + 1) => ν)
    (f := fun (i : Fin D) (g : Parisi.Cascade.Branches (i.val + 1) → V) => g (c i))
    (fun i => measurable_pi_apply (c i))
  have hν : ∀ i : Fin D,
      (Measure.infinitePi fun _ : Parisi.Cascade.Branches (i.val + 1) => ν).map
        (fun g : Parisi.Cascade.Branches (i.val + 1) → V => g (c i)) = ν :=
    fun i => Measure.infinitePi_map_eval _ (c i)
  refine h.trans ?_
  congr 1
  funext i
  exact hν i

private theorem flatten_map (D : ℕ) (T : Type) :
    (Measure.infinitePi fun _ : Fin D =>
        Measure.infinitePi fun _ : T => gaussianReal 0 1).map
      (MeasurableEquiv.curry (Fin D) T ℝ).symm =
      Measure.infinitePi fun _ : Fin D × T => gaussianReal 0 1 :=
  Measure.infinitePi_map_curry_symm (fun _ _ => gaussianReal 0 1)

public theorem AKPathProjection : Parisi.AKPathProjectionStatement := by
  intro d L α
  have hP : MeasurePreserving
      (fun z : Parisi.Cascade.Marks (Parisi.Spatial.depth d) (Parisi.Spatial.Vec d L) =>
        fun i : Fin (Parisi.Spatial.depth d) => z i (Parisi.Cascade.child α i))
      (Parisi.akMarksLaw d L).toMeasure
      (Measure.infinitePi fun _ : Fin (Parisi.Spatial.depth d) =>
        (Parisi.iid (Parisi.Torus d L)).toMeasure) :=
    { measurable := measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply (Parisi.Cascade.child α i)).comp (measurable_pi_apply i)
      map_eq := pick_map (Parisi.Spatial.depth d) (Parisi.Spatial.Vec d L)
        (fun i => Parisi.Cascade.child α i) (Parisi.iid (Parisi.Torus d L)).toMeasure }
  have hQ : MeasurePreserving (MeasurableEquiv.curry (Fin (Parisi.Spatial.depth d))
        (Parisi.Torus d L) ℝ).symm
      (Measure.infinitePi fun _ : Fin (Parisi.Spatial.depth d) =>
        Measure.infinitePi fun _ : Parisi.Torus d L => gaussianReal 0 1)
      (Measure.infinitePi fun _ : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L =>
        gaussianReal 0 1) :=
    { measurable := (MeasurableEquiv.curry (Fin (Parisi.Spatial.depth d))
        (Parisi.Torus d L) ℝ).symm.measurable
      map_eq := flatten_map (Parisi.Spatial.depth d) (Parisi.Torus d L) }
  exact hQ.comp hP
end Parisi.AuxKernel.Proofs

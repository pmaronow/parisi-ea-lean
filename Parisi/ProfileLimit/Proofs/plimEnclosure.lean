module
public import Parisi.ProfileLimit.Statements.Translation
public import Mathlib.Topology.Order.ProjIcc

namespace Parisi.ProfileLimit.Proofs

private theorem clip_continuous_aux (C : Parisi.Local.Radius) :
    Continuous (Parisi.Local.clip C) := by
  unfold Parisi.Local.clip
  exact continuous_projIcc

private theorem enclose_continuous_aux (C : Parisi.Local.Radius) :
    Continuous (Parisi.Local.enclose C) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hR : Continuous fun R : Parisi.Arr => (R i j).val :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  exact (clip_continuous_aux C).comp hR

private theorem clip_unit_aux (x : Parisi.Signed) :
    Parisi.Local.clip Parisi.plimUnit x.val = x := by
  unfold Parisi.Local.clip
  exact Set.projIcc_of_mem _ x.2

private theorem enclose_plimUnit_aux :
    Parisi.Local.enclose Parisi.plimUnit = id := by
  funext R i j
  exact clip_unit_aux (R i j)

private theorem enclosed_plimUnit_aux (ν : Parisi.OrderLaw) :
    Parisi.Local.enclosed Parisi.plimUnit ν = Parisi.rpc ν := by
  apply MeasureTheory.ProbabilityMeasure.toMeasure_injective
  have hmap := congrArg (fun f : Parisi.Arr → Parisi.Overlaps Parisi.plimUnit.val =>
    (Parisi.rpc ν).toMeasure.map f) enclose_plimUnit_aux
  exact hmap.trans MeasureTheory.Measure.map_id

public theorem plimEnclosure : Parisi.plimEnclosureStatement :=
  ⟨fun C => (enclose_continuous_aux C).measurable,
    fun x => clip_unit_aux x,
    fun ν => enclosed_plimUnit_aux ν⟩

end Parisi.ProfileLimit.Proofs

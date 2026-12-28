module
public import Parisi.TorusProfile.Statements.Disorder

public section
open MeasureTheory
namespace Parisi

theorem tpProject_of_reindex (reindex : tpReindexStatement) : tpProjectStatement := by
  intro I J X _ μ _ j hj
  have restrict : MeasurePreserving ((Set.range j).domRestrict (π := fun _ => X))
      (Measure.infinitePi fun _ : I => μ) (Measure.infinitePi fun _ : Set.range j => μ) :=
    ⟨Set.measurable_restrict _, Measure.infinitePi_map_restrict' _⟩
  exact (reindex _ _ X μ (Equiv.ofInjective j hj)).comp restrict

theorem tpScaleVector_of_coordinate (coord : tpCoordinateStatement) :
    tpScaleVectorStatement := by
  intro p d L
  let _ : IsProbabilityMeasure standard := by unfold standard; infer_instance
  have meas := fun q : TPIndex d L => (coord p d q.2).measurable
  refine ⟨Measurable.of_eval (fun q => (meas q).comp (measurable_pi_apply q)), ?_⟩
  have h := Measure.infinitePi_map_pi (fun _ : TPIndex d L => standard)
    (f := fun q => tpScale p q.2) meas
  have factors : (fun q : TPIndex d L => standard.map (tpScale p q.2)) =
      (fun q : TPIndex d L => tpFactor p q.2) :=
    funext fun q => (coord p d q.2).map_eq
  rw [factors] at h
  exact h

theorem tpDisorder_of_projection (project : tpProjectStatement)
    (selectInj : tpSelectInjStatement) (scale : tpScaleVectorStatement) :
    tpDisorderStatement := by
  intro p d L b hb
  let _ : IsProbabilityMeasure standard := by unfold standard; infer_instance
  let _ : ∀ j : Option (Axis d), IsProbabilityMeasure (tpFactor p j) := by
    intro j
    unfold tpFactor
    infer_instance
  have proj := project _ _ ℝ standard (tpSelect b) (selectInj d L b hb)
  have regroup : MeasurePreserving (MeasurableEquiv.curry (Torus d L) (Option (Axis d)) ℝ)
      (Measure.infinitePi fun q : TPIndex d L => tpFactor p q.2)
      (disorder p d (Torus d L)).toMeasure :=
    ⟨MeasurableEquiv.measurable _,
      Measure.infinitePi_map_curry (fun (_ : Torus d L) (j : Option (Axis d)) =>
        tpFactor p j)⟩
  exact regroup.comp ((scale p d L).comp proj)

end Parisi

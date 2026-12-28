module
public import Parisi.Maxima.Statements.Increments

namespace Parisi.Maxima.Proofs

open MeasureTheory

private theorem abs_diff_event_measurableSet {T : Type} (v w : T) (t : ℝ) :
    MeasurableSet {z : T → ℝ | t ≤ |z v - z w|} := by
  apply measurableSet_le measurable_const
  fun_prop

private theorem eq_event_measurableSet {T : Type} (v w : T) :
    MeasurableSet {z : T → ℝ | z v = z w} :=
  measurableSet_eq_fun (measurable_pi_apply v) (measurable_pi_apply w)

public theorem MaximaPushEvents : Parisi.MaximaPushEventsStatement := by
  intro Ω T _ P X hX v w
  dsimp only
  refine ⟨fun h => ?_, fun t => ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff hX.aemeasurable (eq_event_measurableSet v w)).mpr ?_
    exact ae_of_all _ (fun x => h x)
  · rw [ProbabilityMeasure.toMeasure_map]
    exact map_measureReal_apply hX (abs_diff_event_measurableSet v w t)

end Parisi.Maxima.Proofs

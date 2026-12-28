module
public import Parisi.PinRemoval.Statements.Cut

namespace Parisi.PinRemoval.Proofs

open MeasureTheory

private lemma pinWeight_singleton_meas (d : Parisi.Dim) (b : Parisi.Spatial.Leaves d) :
    Measurable (fun w : Parisi.PinRemoval.Weights d => w.toMeasure.real {b}) := by
  have h : Measurable (fun w : Parisi.PinRemoval.Weights d => w.toMeasure {b}) :=
    (Measure.measurable_coe (measurableSet_singleton b)).comp measurable_subtype_coe
  exact h.ennreal_toReal

private lemma pinWeight_retained_meas (d : Parisi.Dim) (S : Finset (Parisi.Spatial.Leaves d)) :
    Measurable (fun w : Parisi.PinRemoval.Weights d => Parisi.PinRemoval.retained S w) := by
  unfold Parisi.PinRemoval.retained
  exact Finset.measurable_sum _ fun b _ => pinWeight_singleton_meas d b

public theorem pinRemovalWeightMeas : Parisi.pinRemovalWeightMeasStatement := by
  intro d S a
  unfold Parisi.PinRemoval.cutWeight
  refine Measurable.ite ?_ measurable_const (pinWeight_singleton_meas d a.val)
  exact (pinWeight_retained_meas d S) (measurableSet_singleton 0)

end Parisi.PinRemoval.Proofs

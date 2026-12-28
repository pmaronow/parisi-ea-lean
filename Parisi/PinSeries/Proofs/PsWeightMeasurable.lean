module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

private lemma measurable_singleton_real (d : Dim) (x : Leaves d) :
    Measurable (fun w : Law (Leaves d) => w.toMeasure.real {x}) := by
  have hs : MeasurableSet ({x} : Set (Leaves d)) := measurableSet_singleton x
  have h1 : Measurable (fun w : Law (Leaves d) => w.toMeasure {x}) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  exact h1.ennreal_toReal

private lemma measurable_boxMass (d : Dim) (r : ℕ) :
    Measurable (fun w : Law (Leaves d) => psBoxMass r w) := by
  unfold psBoxMass
  exact Finset.measurable_sum Finset.univ
    (fun α _ => measurable_singleton_real d α.val)

private lemma measurable_leaf_real (d : Dim) (r : ℕ) (α : PsLeaf d r) :
    Measurable (fun w : Law (Leaves d) => w.toMeasure.real {α.val}) :=
  measurable_singleton_real d α.val

public theorem PsWeightMeasurable : Parisi.PsWeightMeasurableStatement := by
  intro d r α
  unfold Parisi.psWeight
  have hpos : MeasurableSet {w : Law (Leaves d) | 0 < Parisi.psBoxMass r w} :=
    measurableSet_lt measurable_const (measurable_boxMass d r)
  have hdiv : Measurable (fun w : Law (Leaves d) =>
      w.toMeasure.real {α.val} / Parisi.psBoxMass r w) :=
    (measurable_leaf_real d r α).div (measurable_boxMass d r)
  exact Measurable.ite hpos hdiv measurable_const

end Parisi.PinSeries.Proofs

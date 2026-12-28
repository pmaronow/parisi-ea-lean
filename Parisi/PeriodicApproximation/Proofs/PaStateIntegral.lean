module
public import Parisi.PeriodicApproximation.Statements.Witness

namespace Parisi.PeriodicApproximation.Proofs

open MeasureTheory

public theorem PaStateIntegral : Parisi.PaStateIntegralStatement := by
  intro hw d X inst Q T hT H
  have : BorelSpace (Law (Spin (Lattice d))) := (hw.1 (Spin (Lattice d))).1
  have hHm : Measurable H := H.continuous.measurable
  have hHi : Integrable H (Q.toMeasure.map T) :=
    BoundedContinuousFunction.integrable (μ := Q.toMeasure.map T) H
  have hcomp : Integrable (fun x => H (T x)) Q.toMeasure :=
    hHi.comp_measurable hT
  refine ⟨hHm, hHi, hcomp, ?_⟩
  exact integral_map hT.aemeasurable hHi.aestronglyMeasurable

end Parisi.PeriodicApproximation.Proofs

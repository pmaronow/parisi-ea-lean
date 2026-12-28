module
public import Parisi.PoissonWeights.Statements.Slots
public import Parisi.Cascade.Interface

public section
open MeasureTheory
namespace Parisi.PoissonWeights
open Cascade Contracts

theorem cloudSlots_of_laplace (ha : PoissonArrivalStatement) (ht : SlotTestStatement)
    (hm : BadCountMeasurableStatement) (ho : LaplaceOneStatement) (hr : ReadSlotsStatement) :
    CloudSlotsStatement := by
  intro a h
  have he := ha a h badCost ht.1 ht.2.1
  rw [ht.2.2 a] at he
  have hz : (∫⁻ e, expMinus (cloudSum badCost e) ∂(arrivals a).toMeasure) = 1 := by
    simpa [expMinus] using he
  exact (ho _ _ _ (hm ht.1) hz).mono hr

theorem forestSlots_of_cloud (hc : CloudSlotsStatement) : ForestSlotsStatement := by
  intro r m h
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun β => ?_
  have hp := measurePreserving_eval_infinitePi
    (fun i : Fin r => Measure.infinitePi fun _ : Branches i.val =>
      (arrivals (m i)).toMeasure) i
  have hq := measurePreserving_eval_infinitePi
    (fun _ : Branches i.val => (arrivals (m i)).toMeasure) β
  exact (hq.comp hp).quasiMeasurePreserving.ae (hc _ (h.2 i))

end Parisi.PoissonWeights

module
public import Parisi.HilbertRepresentation.Statements.Triangle

public section
open MeasureTheory OverlapPaper
namespace Parisi

theorem hrProjection : HrProjectionStatement := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.of_eval fun p =>
      (measurable_pi_apply p.val.2).comp (measurable_pi_apply p.val.1)
  · exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  · exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (continuous_completeArray i j).measurable

theorem hrRestore : HrRestoreStatement := by
  intro R hg hd
  funext i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact completeArray_of_lt _ h
  · exact (completeArray_self _ i).trans (hd i).symm
  · exact (completeArray_of_gt _ h).trans (congrArg Subtype.val (hg.1 j i))

theorem hrAERestore_of_restore (hr : HrRestoreStatement) : HrAERestoreStatement := by
  intro P hg hd
  filter_upwards [hg.1, hd] with R hR hdiag
  exact hr R hR hdiag

theorem hrUpperSupport_of_matrix (hm : HrMatrixStatement) (hp : HrProjectionStatement)
    (hr : HrAERestoreStatement) : HrUpperSupportStatement := by
  intro P hg hd
  have hs := isClosed_GramArrays.measurableSet
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hp.1 hs]
  apply (mem_ae_iff_prob_eq_one (hs.preimage hp.1)).mp
  filter_upwards [hg.1, hr P hg hd] with R hR he
  intro n
  unfold principalMatrix
  rw [he]
  exact hm R hR n

theorem hrRoundTrip_of_restore (hp : HrProjectionStatement) (hr : HrAERestoreStatement) :
    HrRoundTripStatement := by
  intro P hg hd
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hp.2.2 hp.1]
  exact Measure.map_congr (hr P hg hd)

theorem hrTriangle_of_conversions (hp : HrProjectionStatement) (hr : HrAERestoreStatement)
    (hs : HrUpperSupportStatement) (hx : HrExchangeStatement) (ht : HrRoundTripStatement) :
    HrTriangleStatement := by
  intro P hg hd
  exact ⟨hs P hg hd, hx hp.1 P hg (hr P hg hd), ht P hg hd⟩

theorem hrTriangle_of_leaves (hm : HrMatrixStatement) (hx : HrExchangeStatement) :
    HrTriangleStatement := by
  have hr := hrAERestore_of_restore hrRestore
  exact hrTriangle_of_conversions hrProjection hr (hrUpperSupport_of_matrix hm hrProjection hr)
    hx (hrRoundTrip_of_restore hrProjection hr)

end Parisi

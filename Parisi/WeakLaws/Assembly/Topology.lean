module
public import Parisi.WeakLaws.Statements.Topology
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace Filter Set Topology
namespace Parisi

theorem wlCompact_of_borel (hb : wlLawBorelStatement) : wlCompactStatement := by
  intro X _ _ _ _ _
  refine ⟨hb X, ?_⟩
  intro P Q
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact ⟨fun h f => h f.toContinuousMap, fun h f => h (BoundedContinuousFunction.mkOfCompact f)⟩

theorem wlPort_of_compact_open (hw : wlCompactStatement) (ho : wlOpenMassStatement) :
    wlPortStatement := by
  intro k P Q h O hO t ht
  let : BorelSpace (Law Signed) := (hw Signed).1
  have htend := ((hw (Fin k → Law Signed)).2 P Q).mp h
  have hnb := (ho (Fin k → Law Signed) O hO t).mem_nhds (x := Q) ht
  exact (htend.eventually hnb).mono fun _ he => le_of_lt he

theorem wlInterval_of_open (ho : wlOpenMassStatement) : wlIntervalStatement :=
  fun I hI => ho Signed {x | x.val ∈ I} (hI.preimage continuous_subtype_val)

theorem wlSigned_of_retract (hr : wlRetractStatement) : wlSignedStatement :=
  ⟨ProbabilityMeasure.continuous_map hr.1, hr.2.2.2.2.injective⟩

theorem wlTopology_of_parts (hb : wlLawBorelStatement) (ho : wlOpenMassStatement)
    (hr : wlRetractStatement) : wlTopologyStatement :=
  let hw := wlCompact_of_borel hb
  ⟨hw, wlPort_of_compact_open hw ho, wlInterval_of_open ho, wlSigned_of_retract hr⟩

end Parisi

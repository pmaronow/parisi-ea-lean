module
public import Parisi.ProfileLimit.Statements.Concentration
public import Parisi.Core.Interface
public import Parisi.Local.Interface
public import Parisi.Cascade.Interface

public section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts

theorem plimIncrement_of_restoration (hs : StabilityStatement) (hn : NearFullStatement) :
    plimIncrementStatement := by
  intro p C D hD
  obtain ⟨α, s, _, _, _, _, _, _, hrest⟩ := hn p C D hD
  obtain ⟨hv, C', _, hr, hc, ha⟩ := hrest
  have hd := hs p C C' D (fun n => restored (D n).K (α n) (s n)) hv hD hr hc
  simpa only [sub_zero, sub_sub_cancel] using ha.sub hd

theorem plimMixtureUpper_of_trace (hi : plimIncrementStatement)
    (hl : LowerStatement) (hp : PermutationsStatement) (ht : plimTraceLimitStatement) :
    plimMixtureUpperStatement := by
  intro p C D hD Y hY _
  have he := (hl p C D hD).2 Y hY
  refine ht (fun k => increment p (D k).K) (fun k => first p (D k).K)
    (fun k => second p (D k).K) (fun k => defect (D k).K) (fun k => thin (D k).K)
    (p.t / 4) C.val _ _ (div_nonneg p.ht.le (by norm_num)) (hi p C D hD)
    hD.2.2.1 hD.2.2.2 ?_ he.2.2.2.2
  exact (hD.2.1.eventually (eventually_ge_atTop 2)).mono fun k hk =>
    (hp p (D k).V (D k).K C hk (D k).valid (hD.1 k)).2.2

theorem plimConcentration_of_minimum (hu : plimMixtureUpperStatement)
    (hw : WeakLawsStatement) (hm : ParisiMinimumStatement)
    (hi : plimFunctionalIntegrableStatement) (hz : plimMinAeqStatement) :
    plimConcentrationStatement := by
  intro p C D hD Y hY
  have hI := hi (hw.1 UnitQ).1 p (hm.2 p).1 Y
  obtain ⟨hmin, huniq⟩ := hm.1 p
  exact (hz p Y hI hmin (hu p C D hD Y hY hI)).mono fun ν he =>
    huniq ν (fun η => he.le.trans (hmin η))

end Parisi

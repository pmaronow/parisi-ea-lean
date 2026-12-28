module
public import Parisi.PinSeries.Statements.Average

public section
namespace Parisi
open Contracts Spatial Cascade
open scoped Classical

theorem psSection_of_rows (finite : PsFiniteComparisonStatement) (aux : AuxKernelStatement)
    (base : PsBoxBaseStatement) (row : PsEdgeRowStatement) (mask : PsEdgeMaskStatement)
    (phys : PsPhysicalStatement) (marks : PsMarkEnergyStatement)
    (total : PsTotalEnergyStatement) (ext : PsExteriorRowsStatement) : PsSectionStatement := by
  intro p d L K hv hr i B n U hU hn r w
  exact finite p d L _ _ (psRows p K i r) (psWeight r w) B (psMask r B)
    (base d r w).1 (fun h => total p d L r K i B h
      (phys row mask p d L K hv hr B h.1) (marks aux p d L r i B h))
    (ext p d L r K i B) n U hU hn

theorem psBoxComparison_of_sections (sections : PsSectionStatement)
    (spin : SpinKernelStatement) (test : PsTestStatement)
    (level : PsProjectLevelStatement) (project : PsProjectRuleStatement)
    (reorder : PsReorderStatement) (join : PsJoinStatement) (split : PsSplitRuleStatement)
    (weights : PsWeightMeasurableStatement) (cut : PsCutMeasurableRuleStatement)
    (prod : PsProductIntegralStatement) (avg : PsAveragingStatement)
    (pull : PsPullbackStatement) : PsBoxComparisonStatement := by
  intro p d L K hv hr i B n U hU hn r
  have hs := split (project level) reorder join d L r
  have hm := cut spin weights p d L r K i B
  exact pull _ _ _ _ _ hs d L _ _ B n U
    (avg prod test _ _ (weightLaw (exponent d)).toMeasure (iid (PsCoord d L r)).toMeasure
      d L (psCut p K i r) _ B n U hU hn hm.1 hm.2 (sections p d L K hv hr i B n U hU hn r))

end Parisi

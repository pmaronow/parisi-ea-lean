module
public import Parisi.GrowingComparison.Assembly.Close
public import Parisi.GrowingComparison.Assembly.Expectation
public import Parisi.GrowingComparison.Assembly.Iteration
public import Parisi.GrowingComparison.Assembly.Root
public import Parisi.GrowingComparison.Assembly.Scales
public import Parisi.Packages.Interface
import Mathlib.Tactic.NormNum

public section
open Filter
namespace Parisi
open Spatial Contracts

theorem gcUniform_of_point (cap : gcCapacityStatement) (star : StarGeometryStatement → gcStarStatement)
    (est : gcScalesStatement) (point : gcPointStatement) : GrowingComparisonPackageStatement := by
  intro recurs schedule stars series aux pairing spectral spectrum chain kernel _scales geom p a ha
  obtain ⟨disc, c, hc, regime⟩ := recurs p
  obtain ⟨A, hA, sch⟩ := (schedule a ha).1 c hc
  have hA' : 1 ≤ 8*A^2 := Nat.mul_pos (by decide) (pow_pos hA _)
  obtain ⟨D, hD, recAt⟩ := regime (8*A^2) hA'
  obtain ⟨T, hT, pairAt⟩ := pairing p (8*A^2) hA'
  obtain ⟨U, hU, pins, _⟩ := series p
  let C := max (max 128 (9*U)) (max (D+2) T)
  have base : 128 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hu : 9*U ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hd : D+2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have ht : T ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc' : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 128) base
  have first := (schedule a ha).2 D hD
  have last := (schedule a ha).2 (4*C) (mul_pos (by norm_num) hc')
  filter_upwards [sch, recAt, pairAt, star stars p, aux p, spectral p, spectrum, chain.2.1,
    est a U C ha hU base hu, first, last] with d hsch hrec hpair hstar haux hspec hfour hchain
      hest hfirst hlast
  intro L
  have bounds := hest hsch.1
  have size := cap a c A d hA hsch
  obtain ⟨B, W, hw⟩ := hstar L _ size.1 size.2 hsch.2.2.2.1 bounds.one bounds.pins
  exact ⟨(hspec L .original).1, point geom p a c A d L B W U C D T hc' hT hd ht hsch hw bounds
    hfirst hlast (hrec L) (disc d L B) (fun i => pins d L i B) (hpair L)
    (hspec L .original) (hfour L) (hchain L) (kernel p d L) (haux L).2.2⟩

theorem gcPackage_of_leaves
    (factor : gcFactorStatement) (piMeas : gcPiMeasStatement) (integ : gcIntegrateStatement)
    (laws : gcLawsStatement) (rowId : gcRowIdentityStatement) (trunc : gcTruncateStatement)
    (size : gcRowSizeStatement) (exterior : gcExteriorStatement) (fields : gcFieldsStatement)
    (cost : gcExteriorCostStatement) (restore : gcRestoreStatement) (sqCost : gcSquareCostStatement)
    (floorCost : gcFloorCostStatement) (direction : gcDirectionStatement)
    (small : gcFormSmallStatement) (value : gcFormValueStatement) (data : gcNeighborDataStatement)
    (actK : gcNeighborActStatement) (odd : gcParityStatement) (node : gcNodeInputStatement)
    (split : gcSplitStatement) (cancel : gcCancelStatement) (single : gcSingleStatement)
    (threshold : gcThresholdStatement) (range : gcLogRangeStatement)
    (bounds : gcBudgetRangeStatement) (pay : gcPinCostStatement) (rank : gcRankExpStatement)
    (tiny : gcSmallExpStatement) (limits : gcLimitsStatement) (power : gcPowerStatement)
    (ratio : gcRatioStatement) (fourth : gcFourthStatement) (cap : gcCapacityStatement)
    (reg : gcRegimeStatement) (advance : gcAdvanceStatement) (substStep : gcSubstituteStatement)
    (collect : gcCollectStatement) (expand : gcExpandStatement) (cross : gcCrossStatement)
    (subtract : gcSubtractStatement) (pinArith : gcPinArithmeticStatement)
    (unpin : gcUnpinStatement) (err : gcAuxErrorStatement) : GrowingComparisonPackageStatement := by
  have law := gcExpectation_of_integrals (gcCylinder_of_factor factor piMeas) integ laws
  have hi := gcHighTransfer_of_delete (gcDelete_of_row rowId trunc size)
    exterior fields cost restore sqCost floorCost
  have root := gcRoot_of_fields direction (gcLeft_of_neighbors small value data actK)
    (gcRight_of_form small value) odd node split cancel single fields
  have est := gcScales_of_threshold threshold range bounds pay (gcRank_of_exp rank) tiny
  have init := gcInitial_of_regime reg
  have lo := gcLow_of_iteration init (gcIteration_of_recursion reg advance)
    (gcPositive_of_root root advance) substStep collect
  have point := gcPoint_of_close law direction fields init (gcControl_of_scales limits power ratio)
    hi lo (gcPinned_of_split split fields expand cross subtract pinArith)
    (gcClose_of_pins unpin err fourth)
  exact gcUniform_of_point cap gcStar_of_geometry est point

end Parisi

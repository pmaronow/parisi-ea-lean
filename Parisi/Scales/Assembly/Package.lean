module

public import Parisi.Packages.Interface
public import Parisi.Scales.Assembly.Growth
public import Parisi.Scales.Assembly.Rounding
public import Parisi.Scales.Assembly.Whole

public section
namespace Parisi
open Contracts

theorem scalesPackage_of_growth_rounding_whole (hg : scalesGrowthStatement)
    (hr : scalesRoundingStatement) (hw : scalesWholeStatement) : ScalesPackageStatement := by
  intro hgeom
  refine ⟨hg.1, ?_⟩
  intro a ha
  exact ⟨hg.2.1 a ha, hg.2.2 a ha, hr a ha, hw hgeom a ha⟩

theorem scalesPackage_of_leaves (heq : scalesLogRatioStatement) (hdrift : scalesDriftStatement)
    (hlinear : scalesLinearTransferStatement) (hceil : scalesCeilingStatement)
    (hcast : scalesDistanceCastStatement) : ScalesPackageStatement := by
  have hg := scalesGrowth_of_comparison heq hdrift
  have hr := scalesRounding_of_growth hg hlinear hceil
  have hw := scalesWhole_of_size_distances (scalesSize_of_sideGrowth scalesSideGrowth)
    (scalesWholeDistances_of_rounding hr hcast)
  exact scalesPackage_of_growth_rounding_whole hg hr hw

end Parisi

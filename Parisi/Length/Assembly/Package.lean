module
public import Parisi.Length.Assembly.Bounds
public import Parisi.Packages.Interface

public section
namespace Parisi
open Parisi.Contracts

theorem lengthPackage_of_first_comparison (hfirst : lengthFirstDistanceStatement)
    (hlog : lengthLogComparisonStatement) : LengthPackageStatement := by
  intro _ _
  have ht := lengthThreshold_of_first_empty hfirst (lengthEmpty_of_first hfirst)
  exact length_of_scaleBound_logIff (lengthScaleBound_of_strict_threshold lengthStrict ht)
    (lengthLogIff_of_first_comparison hfirst hlog)

end Parisi

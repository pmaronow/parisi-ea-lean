module
public import Parisi.ParisiMinimum.Assembly.Convexity
public import Parisi.ParisiMinimum.Assembly.Grid
public import Parisi.ParisiMinimum.Assembly.Minimum
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts ParisiMinimum

theorem parisiMinimum_of_unique_convex (hu : UniqueMinimumStatement)
    (hc : ConvexFunctionalStatement) (hstrict : ParisiConvexityStatement)
    (hr : FiniteRecursionStatement) : ParisiMinimumStatement :=
  ⟨minimizer_of_unique hu hr, fun p => ⟨(hr.2 p).1, hc hstrict hr.1 p⟩⟩

theorem parisiMinimumPackage_of_leaves (ha : StrictAverageStatement) (hb : BoundaryMixStatement)
    (hl : TrialLiftStatement) (hm : GridMatchStatement) (hs : ScaleStatement)
    (hp : PairFromGridStatement) : ParisiMinimumPackageStatement :=
  fun hstrict hr _ =>
    parisiMinimum_of_unique_convex
      (uniqueMinimum_of_adapters (gridExtension_of_leaves hl hm) hs hp)
      (convexFunctional_of_strict (strictFunctional_of_average ha momentMix_of_integral) hb)
      hstrict hr

end Parisi

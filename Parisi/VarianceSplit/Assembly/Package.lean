module
public import Parisi.VarianceSplit.Assembly.Fixed
public import Parisi.VarianceSplit.Assembly.Limits
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Parisi.Contracts

theorem varianceSplitPackage_of_leaves (hp : vsPairFactorStatement)
    (he : vsEvaluationIntegrableStatement) (ht : vsWindowTestStatement)
    (hs : vsScalarSplitStatement) : VarianceSplitPackageStatement := by
  intro hr hw
  have hm := vsFixedMean_of_replicas hr
  have hq := vsFixedSquare_of_pairFactor hr hm hp
  have hi := vsConditionalMoments_of_evaluation hr hw he
  have h := vsThreeLimits_of_mean_square (vsMeanLimit_of_fixedMean ht hm hi)
    (vsSquareLimit_of_fixedSquare ht hq hi)
  exact vsVarianceSplit_of_threeLimits h hi hs

end Parisi

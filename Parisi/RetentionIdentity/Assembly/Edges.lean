module
public import Parisi.RetentionIdentity.Statements.Edges

@[expose] public section
namespace Parisi
open Contracts

theorem riEdges_of_leaves (spin : SpinKernelStatement) (fin : riFiniteStatement)
    (signs : riSignTestStatement) (bounds : riPairRangeStepStatement)
    (sums : riSpinSumStepStatement) (edge : riMomentStepStatement)
    (fiber : riFiberStatement) (count : riCountStepStatement)
    (ordered : riOrderedStepStatement) (corr : riCorrectionStepStatement)
    (first : riFirstBoundsStepStatement) : riEdgesStatement := by
  have q := bounds spin signs
  have m := edge spin q (sums spin signs)
  have tr := fin.2.2.2.2.2.1
  exact ⟨corr (ordered (count fiber) m) tr, first q tr⟩

end Parisi

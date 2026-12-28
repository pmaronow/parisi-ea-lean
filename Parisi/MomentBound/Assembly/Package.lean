module
public import Parisi.MomentBound.Assembly.Rows
public import Parisi.MomentBound.Assembly.Law
public import Parisi.MomentBound.Assembly.Tests
public import Parisi.MomentBound.Assembly.Self
public import Parisi.MomentBound.Assembly.Scalar
public import Parisi.MomentBound.Assembly.Transfer
public import Parisi.MomentBound.Assembly.Uniform
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem momentBoundPackage_of_leaves
    (hUnit : MbUnitStatement)
    (hKernelRows : MbKernelRowsStatement)
    (hRep : MbRepStatement)
    (hCoeffBounds : MbCoeffBoundsStatement)
    (hXBound : MbXBoundStatement)
    (hMove : MbMoveStatement)
    (hSwap : MbSwapStatement)
    (hEnergy : MbEnergyStatement)
    (hDiffPower : MbDiffPowerStatement)
    (hFactor : MbFactorStatement)
    (hSquareRoot : MbSquareRootStatement)
    (hInner : MbInnerStatement)
    (hMassInt : MbMassIntStatement)
    (hAverage : MbAverageStatement)
    (hSupport : MbSupportStatement)
    (hFirst : MbFirstStatement)
    (hAt : MbAtStatement)
    (hJensen : MbJensenStatement)
    (hOscMean : MbOscMeanStatement)
    (hMean : MbMeanStatement)
    (hRmsMean : MbRmsMeanStatement)
    (hSmall : MbSmallStatement)
    (hPhi : MbPhiStatement)
    (hApply : MbApplyStatement)
    (hSplit : MbSplitStatement)
    (hFiniteCS : MbFiniteCSStatement)
    (hXi : MbXiStatement)
    (hWeighted : MbWeightedStatement)
    (hCollect : MbCollectStatement)
    (hLogs : MbLogsStatement)
    (hOrders : MbOrdersStatement)
    (hDecay : MbDecayStatement)
    (hAbsorb : MbAbsorbStatement)
    (hYoung : MbYoungStatement)
    (hPowers : MbPowersStatement)
    (hMainTerm : MbMainTermStatement)
    (hSquares : MbSquaresStatement)
    (hCost : MbCostStatement)
    (hRearrange : MbRearrangeStatement)
    (hEligible : MbEligibleStatement)
    (hRawMoment : MbRawMomentStatement)
    (hCombine : MbCombineStatement)
    (hHSq : MbHSqStatement)
    (hHBound : MbHBoundStatement)
    (hPath : MbPathStatement) :
    MomentBoundPackageStatement := by
  have rows := mbRows_of_children hUnit hKernelRows hRep hCoeffBounds hXBound hMove
    hSwap hEnergy hDiffPower hFactor hSquareRoot
  have law := mbLaw_of_children hInner hMassInt hAverage hSupport
  have tests := mbTests_of_children rows law hFirst hAt hJensen hOscMean hMean hRmsMean
  have self := mbSelf_of_children rows law hFirst tests hSmall hPhi hApply hSplit hFiniteCS
    hXi hWeighted hCollect
  have threshold := mbThreshold_of_children hLogs hOrders hDecay hAbsorb
  have close := mbClose_of_children hYoung hPowers hMainTerm hSquares hCost hRearrange
  have aux := mbAuxiliary_of_children threshold self close
  have transfer := mbTransfer_of_children rows law hFirst hEligible hRawMoment
  have extendFact := mbExtend_of_children hHSq hHBound hPath
  intro odd chain level star pin kernel _scales geo
  have neighbors := mbNeighbors_of_children aux hUnit mbEven_of_star transfer hCombine
    odd chain level star pin kernel geo
  exact mbMoment_of_neighbors neighbors chain extendFact

end Parisi

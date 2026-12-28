module
public import Parisi.SwapRemainder.Assembly.Package
public import Parisi.SwapRemainder.Assembly.Split
public import Parisi.SwapRemainder.Assembly.Taylor
public import Parisi.SwapRemainder.Assembly.Law
public import Parisi.SwapRemainder.Assembly.Score
public import Parisi.SwapRemainder.Assembly.Tail
public import Parisi.SwapRemainder.Assembly.OddTools
public import Parisi.SwapRemainder.Assembly.OddTail
public import Parisi.SwapRemainder.Assembly.Mask
public import Parisi.SwapRemainder.Assembly.PinSum

public section
namespace Parisi

theorem swapRemainder_of_leaves
    (hSplit : SRSplitStatement)
    (hDominated : SRDominatedStatement)
    (hCompare : SRCompareStatement)
    (hAverage : SRAverageStatement)
    (hTaylorIntegral : SRTaylorIntegralStatement)
    (hTaylorKernel : SRTaylorKernelStatement)
    (hWeightedTaylor : SRWeightedTaylorStatement)
    (hFiber : SRFiberStatement)
    (hInner : SRInnerStatement)
    (hKernelAtom : SRKernelAtomStatement)
    (hMix : SRMixStatement)
    (hFixedPair : SRFixedPairStatement)
    (hScoreSupport : SRScoreSupportStatement)
    (hScoreWithin : SRScoreWithinStatement)
    (hScoreShell : SRScoreShellStatement)
    (hScoreKernelFromShell : SRScoreKernelFromShellStatement)
    (hScoreRowsFromKernel : SRScoreRowsFromKernelStatement)
    (hScorePair : SRScorePairStatement)
    (hScoreTranslate : SRScoreTranslateStatement)
    (hScoreTriangle : SRScoreTriangleStatement)
    (hScoreCount : SRScoreCountStatement)
    (hScoreInduction : SRScoreInductionStatement)
    (hScoreWeight : SRScoreWeightStatement)
    (hScoreCrude : SRScoreCrudeStatement)
    (hScoreMean : SRScoreMeanStatement)
    (hScoreTop : SRScoreTopStatement)
    (hScoreCosts : SRScoreCostsStatement)
    (hAtoms : SRAtomsStatement)
    (hPoint : SRPointStatement)
    (hSigns : SRSignsStatement)
    (hMomentCost : SRMomentCostStatement)
    (hPullback : SRPullbackStatement)
    (hOddEta : SROddEtaStatement)
    (hOddForm : SROddFormStatement)
    (hOddMatrix : SROddMatrixStatement)
    (hOddBounds : SROddBoundsStatement)
    (hOddTranspose : SROddTransposeStatement)
    (hOddMean : SROddMeanStatement)
    (hOddSupport : SROddSupportStatement)
    (hOddNorm : SROddNormStatement)
    (hOddGap : SROddGapStatement)
    (hOddRows : SROddRowsStatement)
    (hOddOsc : SROddOscStatement)
    (hOddScale : SROddScaleStatement)
    (hMaskPowers : SRMaskPowersStatement)
    (hMaskThreshold : SRMaskThresholdStatement)
    (hMaskCount : SRMaskCountStatement)
    (hMaskAtom : SRMaskAtomStatement)
    (hMaskList : SRMaskListStatement)
    (hMaskError : SRMaskErrorStatement)
    (hMaskSchur : SRMaskSchurStatement)
    (hMaskPerturb : SRMaskPerturbStatement)
    (hMaskHits : SRMaskHitsStatement)
    (hMaskSlots : SRMaskSlotsStatement)
    (hMaskAverage : SRMaskAverageStatement)
    (hMaskEvaluate : SRMaskEvaluateStatement)
    (hMaskApply : SRMaskApplyStatement)
    (hPinRegime : SRPinRegimeStatement)
    (hPinWord : SRPinWordStatement)
    (hPinRadius : SRPinRadiusStatement)
    (hPinSquare : SRPinSquareStatement)
    (hPinRoot : SRPinRootStatement)
    (hPinMultiply : SRPinMultiplyStatement)
    (hPinCompare : SRPinCompareStatement) :
    Contracts.SwapRemainderPackageStatement := by
  have pairing := sRPairing_of_split hSplit hDominated hCompare
  have law := sRLaw_of_marked (sRMarked_of_mixture hFiber hInner hKernelAtom hMix hFixedPair)
  have jets := sRScoreJets_of_children hScoreSupport hScoreWithin hScoreShell
    hScoreKernelFromShell hScoreRowsFromKernel hScorePair hScoreTranslate hScoreTriangle
    hScoreCount hScoreInduction hScoreWeight hScoreCrude hScoreMean hScoreTop hScoreCosts
  have rep := sRRepresent_of_taylor hFiber hAtoms hWeightedTaylor
  have hTaylorBound := sRTaylorBound_of_integral hTaylorIntegral hTaylorKernel
  have signed := sRSigned_of_bounds hFiber hAtoms rep hPoint hSigns hTaylorBound hMomentCost
  have site := sRSite_of_pairing hFiber hAtoms hPullback pairing
  have tail := sRTail_of_site site hAverage
  have tools := sROddTools_of_bounds hOddEta hOddForm hOddMatrix hOddBounds
    hOddTranspose hOddMean
  have odd := sROddTail_of_estimates hOddMean hOddSupport hOddNorm hOddGap hOddRows
    hOddOsc hOddScale
  have common := sRCommon_of_estimates law jets signed sRLinear_of_signed tail
    sRTailRaise tools odd
  have scale := sRMaskScale_of_powers hMaskPowers hMaskThreshold
  have variation := sRMaskVariation_of_atoms hMaskCount hMaskAtom hMaskList
  have op := sRMaskOperator_of_schur hMaskCount variation hMaskError hMaskSchur hMaskPerturb
  have norm := sRMaskNorm_of_operator op hMaskEvaluate
  have single := sRMask_of_estimates scale hMaskHits hMaskSlots hMaskAverage norm hMaskApply
  have decay := sRPinDecay_of_square hPinSquare hPinRoot
  have series := sRPinSum_of_uniform hPinRegime hPinWord hPinRadius decay hPinMultiply hPinCompare
  exact swapRemainder_of_common common (sRPinned_of_sum single scale series)

end Parisi

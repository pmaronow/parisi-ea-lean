module
public import Parisi.AuxLevel.Assembly.Bridge
public import Parisi.AuxLevel.Assembly.Scale
public import Parisi.AuxLevel.Assembly.Spatial
public import Parisi.AuxLevel.Assembly.Regularity
public import Parisi.AuxLevel.Assembly.Gaussian
public import Parisi.AuxLevel.Assembly.Observables
public import Parisi.AuxLevel.Assembly.Derivatives
public import Parisi.AuxLevel.Assembly.Isolation
public import Parisi.AuxLevel.Assembly.Bounds

@[expose] public section
namespace Parisi
open Contracts

theorem auxLevelPackage_of_leaves
    (hThreshold : ALThresholdStatement)
    (hCeiling : ALCeilingStatement)
    (hRankCost : ALRankCostStatement)
    (hAbsorb : ALAbsorbStatement)
    (hLeafOne : ALLeafOneStatement)
    (hShiftAction : ALShiftActionStatement)
    (hHighMove : ALHighMoveStatement)
    (hCenterMove : ALCenterMoveStatement)
    (hDiffBound : ALDiffBoundStatement)
    (hPairEval : ALPairEvalStatement)
    (hPairWeights : ALPairWeightsStatement)
    (hMixture : ALMixtureStatement)
    (hSiteMoment : ALSiteMomentStatement)
    (hSpaceSum : ALSpaceSumStatement)
    (hSpaceOrder : ALSpaceOrderStatement)
    (hStartLip : ALStartLipStatement)
    (hTiltParam : ALTiltParamStatement)
    (hTiltDom : ALTiltDomStatement)
    (hJoint : ALJointStatement)
    (hTiltFinite : ALTiltFiniteStatement)
    (hTiltLip : ALTiltLipStatement)
    (hBaseFirst : ALBaseFirstStatement)
    (hBaseSecond : ALBaseSecondStatement)
    (hDenDiff : ALDenDiffStatement)
    (hNumDiff : ALNumDiffStatement)
    (hTiltRatios : ALTiltRatiosStatement)
    (hLogGradient : ALLogGradientStatement)
    (hLogHessian : ALLogHessianStatement)
    (hRatioBound : ALRatioBoundStatement)
    (hInputBounds : ALInputBoundsStatement)
    (hPathGrowth : ALPathGrowthStatement)
    (hGradMeas : ALGradMeasStatement)
    (hHessMeas : ALHessMeasStatement)
    (hPairMeas : ALPairMeasStatement)
    (hHessBound : ALHessBoundStatement)
    (hRefresh : ALRefreshStatement)
    (hRefreshIntegral : ALRefreshIntegralStatement)
    (hModerate : ALModerateStatement)
    (hSliceIBP : ALSliceIBPStatement)
    (hResidualSmall : ALResidualSmallStatement)
    (hLinear : ALLinearStatement)
    (hOrder : ALOrderStatement)
    (hProductSmall : ALProductSmallStatement)
    (hPsiNorm : ALPsiNormStatement)
    (hPsiVec : ALPsiVecStatement)
    (hIncrementVec : ALIncrementVecStatement)
    (hEdgeVec : ALEdgeVecStatement)
    (hTraceRow : ALTraceRowStatement)
    (hTraceOrder : ALTraceOrderStatement)
    (hCovSmall : ALCovSmallStatement)
    (hHessSmall : ALHessSmallStatement)
    (hPosition : ALPositionStatement)
    (hValueDiff : ALValueDiffStatement)
    (hGradDiff : ALGradDiffStatement)
    (hLogDiff : ALLogDiffStatement)
    (hFieldDiff : ALFieldDiffStatement)
    (hProductDiff : ALProductDiffStatement)
    (hScoreBound : ALScoreBoundStatement)
    (hFieldBound : ALFieldBoundStatement)
    (hMultiplierBound : ALMultiplierBoundStatement)
    (hSlots : ALSlotsStatement)
    (hCancel : ALCancelStatement)
    (hTerminal : ALTerminalStatement)
    (hScoreDiff : ALScoreDiffStatement)
    (hDiv : ALDivStatement)
    (hSignedScore : ALSignedScoreStatement)
    (hCollapse : ALCollapseStatement)
    (hZeroBalance : ALZeroBalanceStatement)
    (hDivide : ALDivideStatement)
    (hQuadratic : ALQuadraticStatement)
    (hDiscriminant : ALDiscriminantStatement)
    (hScaleError : ALScaleErrorStatement)
    (hAdjacent : ALAdjacentStatement)
    (hEdgePoint : ALEdgePointStatement)
    (hCombination : ALCombinationStatement)
    (hEndpoints : ALEndpointsStatement)
    (hDiagonal : ALDiagonalStatement)
    (hTraceSum : ALTraceSumStatement)
    (hNormalize : ALNormalizeStatement) :
    AuxLevelPackageStatement := by
  have hLip := alLip_of_tilt hStartLip hTiltParam hTiltDom hJoint hTiltFinite hTiltLip
  have hBaseBounds := alBaseBounds_of_terminal hBaseFirst hBaseSecond
  have hNextBounds := alNextBounds_of_derivatives hDenDiff hNumDiff hTiltRatios hLogGradient hLogHessian
    hRatioBound
  have hBackwardBounds := alBackwardBounds_of_next hLip hTiltParam hTiltDom hTiltFinite hBaseBounds
    hNextBounds
  have hRegular := alRegular_of_bounds hLip hJoint hBackwardBounds hInputBounds hPathGrowth hGradMeas
    hHessMeas hPairMeas hHessBound
  have hTests := alTests_of_growth hModerate
  have hIntegrals := alIntegrals_of_vectors hRegular hTests hProductSmall hPsiNorm hPsiVec hIncrementVec
    hEdgeVec hTraceRow hTraceOrder hCovSmall hHessSmall
  have hCoordinate := alCoordinate_of_refresh hRefresh hRefreshIntegral hModerate hSliceIBP
    hResidualSmall
  have hRealSlot := alRealSlot_of_derivatives hCoordinate alLogMeas_of_path hPosition hValueDiff
    hGradDiff hLogDiff hFieldDiff hProductDiff hScoreBound hFieldBound hMultiplierBound
  have hDeterministic := alDeterministic_of_scores hCancel hTerminal hScoreDiff hDiv hSignedScore
    hCollapse
  have hIsolation := alIsolation_of_slots hRegular hIntegrals hRealSlot hSlots hDeterministic
    hZeroBalance hLinear hDivide
  have hSampling := alSampling_of_one hLeafOne
  have hCompare := alCompare_of_linear hLinear
  have hSquares := alSquares_of_norm alMeanBound_of_comparison hCompare hPsiNorm
  have hErrors := alErrors_of_quadratic hCompare hQuadratic hDiscriminant hScaleError
  have hEdges := alEdges_of_contraction hLinear hOrder hCombination hEdgePoint alEdgeArithmetic_of_bounds
  have hTotal := alTotal_of_edges hEndpoints
  have hTraceTotal := alTraceTotal_of_diagonal hTraceRow hTraceOrder alMeanBound_of_comparison hCompare
    hLinear alTraceMean_of_pointwise hDiagonal alEnergySplit_of_linear hTraceSum
  have hProjection := alProjection_of_totals hIntegrals hSampling hSquares hErrors hAdjacent hEdges
    hTotal hTraceTotal hNormalize
  have hScale := alScale_of_bounds hThreshold hCeiling hRankCost hAbsorb
  have hHighBound := alHighBound_of_projection hShiftAction hCenterMove hDiffBound
  have hSpatial := alSpatial_of_sites hShiftAction hHighMove hHighBound hPairEval hPairWeights hMixture
    hSiteMoment hSpaceSum hSpaceOrder
  exact auxLevelPackage_of_estimates hIsolation hProjection hScale hSpatial

end Parisi

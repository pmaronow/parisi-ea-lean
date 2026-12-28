module
public import Parisi.ExchangeScore.Assembly.Rows
public import Parisi.ExchangeScore.Assembly.Finite
public import Parisi.ExchangeScore.Assembly.Trace
public import Parisi.ExchangeScore.Assembly.Tree
public import Parisi.ExchangeScore.Assembly.Endpoint
public import Parisi.ExchangeScore.Assembly.Orders
public import Parisi.ExchangeScore.Assembly.Results
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem xsResults_of_leaves
    (hRow : XsRowStatement)
    (hStar : XsStarStatement)
    (hHit : XsHitStatement)
    (hCollect : XsCollectStatement)
    (hPairBound : XsPairBoundStatement)
    (hCounts : XsCountsStatement)
    (hTriangle : XsTriangleStatement)
    (hScoreSlots : XsScoreSlotsStatement)
    (hNice : XsNiceStatement)
    (hWeights : XsWeightsStatement)
    (hTuples : XsTuplesStatement)
    (hSmooth : XsSmoothStatement)
    (hWeightLine : XsWeightLineStatement)
    (hQuotient : XsQuotientStatement)
    (hProduct : XsProductStatement)
    (hCentered : XsCenteredStatement)
    (hFresh : XsFreshStatement)
    (hRecenter : XsRecenterStatement)
    (hInsertSlots : XsInsertSlotsStatement)
    (hDirection : XsDirectionStatement)
    (hFeature : XsFeatureStatement)
    (hInsertSize : XsInsertSizeStatement)
    (hEnvelope : XsEnvelopeStatement)
    (hSquare : XsSquareStatement)
    (hHalf : XsHalfStatement)
    (hAntisymmetric : XsAntisymmetricStatement)
    (hRelabel : XsRelabelStatement)
    (hBlockSlots : XsBlockSlotsStatement)
    (hBlockSum : XsBlockSumStatement)
    (hAverageBlocks : XsAverageBlocksStatement)
    (hVariance : XsVarianceStatement)
    (hProfileLine : XsProfileLineStatement)
    (hRate : XsRateStatement)
    (hMeasure : XsMeasureStatement)
    (hSample : XsSampleStatement)
    (hFubini : XsFubiniStatement)
    (hRateContinuity : XsRateContinuityStatement)
    (hSlopeBound : XsSlopeBoundStatement)
    (hSlopeIntegral : XsSlopeIntegralStatement)
    (hLift : XsLiftStatement)
    (hIid : XsIidStatement)
    (hMarks : XsMarksStatement)
    (hEnergySwap : XsEnergySwapStatement)
    (hOffsetSwap : XsOffsetSwapStatement)
    (hPinSwap : XsPinSwapStatement)
    (hTupleSwap : XsTupleSwapStatement)
    (hCompareSample : XsCompareSampleStatement)
    (hSpeed : XsSpeedStatement)
    (hGronwall : XsGronwallStatement)
    (hIterSlots : XsIterSlotsStatement)
    (hIterStep : XsIterStepStatement)
    (hIterChain : XsIterChainStatement)
    (hIterSize : XsIterSizeStatement)
    (hTermBound : XsTermBoundStatement)
    (hCoeff : XsCoeffStatement)
    (hRowMove : XsRowMoveStatement)
    : XsResultsStatement := by
  have cov := xsCovariance_of_stars hRow hStar hHit hCollect
  have small := xsScoreBound_of_triangle hRow hPairBound hCounts hTriangle
  have first := xsFirst_of_centered hNice hWeights hTuples hWeightLine hQuotient
    hProduct hCentered hFresh hRecenter hInsertSlots
  have reg := xsRegular_of_first hNice hWeights hTuples hSmooth hInsertSlots first
    hDirection hFeature hInsertSize hEnvelope
  have twice := xsTwice_of_relabel hCounts hFeature hNice hInsertSlots hSquare hHalf
    hAntisymmetric hRelabel hBlockSlots
  have traceEq := xsTrace_of_blocks hNice hBlockSlots twice hBlockSum hAverageBlocks
  have fixedTree := xsConditional_of_trace cov reg traceEq (xsHeatPath_of_regular reg)
    hVariance hRate
  have mix := xsMix_of_fubini hNice hMeasure hSample hProfileLine hFubini
  have calculus := xsTreeCalculus_of_slopes hRateContinuity hSlopeBound hSlopeIntegral
  have path := xsDerivative_of_conditional mix hMeasure fixedTree calculus hScoreSlots
  have env := xsAmbient_of_marks hMeasure hIid hMarks
  have ham := xsHamiltonian_of_swaps hEnergySwap hOffsetSwap
  have change := xsSampleSwap_of_hamiltonian hWeights hTuples ham hPinSwap hTupleSwap
  have endpoint := xsEndpoint_of_ambient hLift env change hNice hMeasure hSample
  have cmp := xsCompare_of_samples hNice hMeasure hSample hCompareSample
  have dom := xsDomination_of_speed hScoreSlots xsStart_of_profile hSpeed hGronwall
  have orders := xsOrders_of_chain hScoreSlots hIterSlots hIterStep hIterChain hIterSize hTermBound
  have facts := xsFacts_of_paths small path cmp endpoint xsStart_of_profile dom orders
  exact xsResults_of_facts facts (xsBaseMoment_of_move hRowMove) hCoeff

theorem exchangeScorePackage_of_results (h : XsResultsStatement) :
    ExchangeScorePackageStatement :=
  xsContract_of_facts h.1

end Parisi

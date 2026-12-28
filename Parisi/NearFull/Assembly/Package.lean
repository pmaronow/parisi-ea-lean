module
public import Parisi.NearFull.Assembly.Factor
public import Parisi.NearFull.Assembly.Rows
public import Parisi.NearFull.Assembly.Selection
public import Parisi.NearFull.Assembly.Transfer
public import Parisi.NearFull.Assembly.Increment
public import Parisi.NearFull.Assembly.Cost
public import Parisi.NearFull.Assembly.Finish
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem nearFullPackage_of_leaves
    (hOffEdge : nfOffEdgeStatement)
    (hNoise : nfNoiseStatement)
    (hBondSum : nfBondSumStatement)
    (hZeroEnergy : nfZeroEnergyStatement)
    (hIsolates : nfIsolatesStatement)
    (hFieldSplit : nfFieldSplitStatement)
    (hPartition : nfPartitionStatement)
    (hProduct : nfProductStatement)
    (hValid : nfValidStatement)
    (hRows : nfRowsStatement)
    (hRowLe : nfRowLeStatement)
    (hMean : nfMeanStatement)
    (hComplete : nfCompleteStatement)
    (hMissingCalc : nfMissingCalcStatement)
    (hMin : nfMinStatement)
    (hWindow : nfWindowStatement)
    (hLossMean : nfLossMeanStatement)
    (hLossArith : nfLossArithStatement)
    (hNonneg : nfNonnegStatement)
    (hLossNear : nfLossNearStatement)
    (hSmall : nfSmallStatement)
    (hDiagonal : nfDiagonalStatement)
    (hFill : nfFillStatement)
    (hLimits : nfLimitsStatement)
    (hTransport : nfTransportStatement)
    (hTotal : nfTotalStatement)
    (hLogSum : nfLogSumStatement)
    (hMarginal : nfMarginalStatement)
    (hPairTest : nfPairTestStatement)
    (hPairNoise : nfPairNoiseStatement)
    (hDelete : nfDeleteStatement)
    (hSubset : nfSubsetStatement)
    (hAverageField : nfAverageFieldStatement)
    (hTraceRow : nfTraceRowStatement)
    (hFiber : nfFiberStatement)
    (hDouble : nfDoubleStatement)
    (hEdgeDelta : nfEdgeDeltaStatement)
    (hCharge : nfChargeStatement)
    (hChargeSum : nfChargeSumStatement)
    (hChargeBounds : nfChargeBoundsStatement)
    (hNormalize : nfNormalizeStatement)
    (hSqueeze : nfSqueezeStatement)
    : NearFullPackageStatement := by
  have energy := nfEnergy_of_bonds hOffEdge hBondSum hZeroEnergy hFieldSplit
  have factor := nfFactor_of_energy energy hNoise hPartition hProduct hZeroEnergy hIsolates
  have control := nfControl_of_rows hValid hRows hRowLe
  have stats := nfStats_of_rows hRows hMean
  have missing := nfMissing_of_complete hComplete hMissingCalc
  have pick := nfPick_of_window missing hMin hWindow hLossMean hLossArith hNonneg hLossNear
  have fixed := nfFixed_of_pick pick hSmall
  have selection := nfSelection_of_fixed fixed hDiagonal hFill hLimits
  have free := nfFree_of_factor factor hTransport hTotal hLogSum
  have pair := nfPair_of_factor factor hTransport hMarginal hPairTest hPairNoise
  have add := nfAddition_of_free free hDelete
  have field := nfField_of_addition add hSubset hRows hMean hAverageField
  have trace := nfTrace_of_pair pair hSubset hTraceRow hMean
  have corr := nfCorrection_of_trace trace stats
  have inc := nfIncrement_of_field control field corr
  have dbl := nfDoubleCost_of_fibers hFiber hDouble hEdgeDelta
  have bound := nfCostBound_of_charge hValid dbl hCharge hChargeSum hChargeBounds hNormalize
  have close := nfClose_of_cost bound hSqueeze
  have reg := nfRegular_of_stats control stats
  have limit := nfRestoredLimit_of_increment inc
  exact nfNearFull_of_selection selection (nfRestore_of_regular reg close limit)

end Parisi

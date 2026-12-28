module
public import Parisi.PinSeries.Statements.Limit
public import Parisi.PinSeries.Statements.Derivatives
public import Parisi.PinSeries.Statements.Growth

@[expose] public section
namespace Parisi

def PsBasicsLeavesStatement : Prop :=
  PsTupleLawStatement ∧ PsTestLawStatement ∧ PsAmbientLawStatement

def PsHeatLeavesStatement : Prop :=
  PsZPositiveStatement ∧ PsRawDerivStatement ∧ PsLogRuleStatement ∧ PsSmoothStatement ∧
  PsLineRuleStatement ∧ PsBlockRuleStatement ∧ PsVarianceStatement ∧ PsSumVarianceStatement ∧
  PsGradientBoundStatement ∧ PsTraceStatement ∧ PsLogSizeStatement ∧ PsBlockSizeStatement ∧
  PsDominationStatement ∧ PsGronwallStatement ∧ PsBlockTraceStatement

def PsFiniteLeavesStatement : Prop :=
  PsBaseWeightsStatement ∧ PsPinRatioStatement ∧ PsProductBlockStatement ∧ PsReadRuleStatement ∧
  PsTupleControlStatement ∧ PsCompareSumStatement ∧ PsZeroSpinStatement ∧
  PsZeroReplicaStatement ∧ PsZeroHamiltonianStatement ∧ PsCostStatement ∧
  PsOrdinaryRuleStatement ∧ PsInverseReturnStatement ∧ PsExteriorReturnStatement

def PsBoxLeavesStatement : Prop :=
  PsBoxBaseStatement ∧ PsProfileStatement ∧ PsEdgeRowStatement ∧ PsEdgeMaskStatement ∧
  PsPhysicalStatement ∧ PsMarkEnergyStatement ∧ PsTotalEnergyStatement ∧ PsExteriorRowsStatement ∧
  PsProjectLevelStatement ∧ PsProjectRuleStatement ∧ PsReorderStatement ∧ PsJoinStatement ∧
  PsSplitRuleStatement ∧ PsWeightMeasurableStatement ∧ PsCutMeasurableRuleStatement ∧
  PsProductIntegralStatement ∧ PsAveragingStatement ∧ PsPullbackStatement

def PsLimitLeavesStatement : Prop :=
  PsExhaustStatement ∧ PsNormalizeStatement ∧ PsMarkDotStatement ∧ PsRowDotStatement ∧
  PsHamiltonianRuleStatement ∧ PsSpinLimitStatement ∧ PsConditionalLimitStatement ∧
  PsEvalLimitStatement ∧ PsFatouStatement ∧ PsMeanLimitStatement ∧ PsPassRuleStatement

def PsDerivativeLeavesStatement : Prop :=
  PsDScoreFirstStatement ∧ PsDEraseStatement ∧ PsDPairStatement ∧ PsDScoreSumStatement ∧
  PsDTermBoundStatement ∧ PsDTowerStatement ∧ PsDAlongStatement ∧ PsDSupStatement ∧
  PsDCancelStatement ∧ PsDPolynomialStatement ∧ PsDCombineStatement ∧
  PsDInteriorStatement ∧ PsDEndpointStatement

def PsGrowthLeavesStatement : Prop :=
  PsBinBoundStatement ∧ PsGUpperCostStatement ∧ PsGOrderStatement ∧ PsGLogCostStatement ∧
  PsGPinCostStatement ∧ PsGRootStatement ∧ PsGPolynomialStatement ∧ PsGExponentsStatement ∧
  PsGProductStatement ∧ PsGSquareStatement ∧ PsGConstantsStatement ∧ PsGBudgetStatement

end Parisi

module
public import Parisi.OddIteration.Assembly.Control
public import Parisi.OddIteration.Assembly.Tree
public import Parisi.OddIteration.Assembly.Cost
public import Parisi.OddIteration.Assembly.Envelope
public import Parisi.OddIteration.Assembly.Ends
public import Parisi.OddIteration.Assembly.Terminal
public import Parisi.OddIteration.Assembly.Collect
public import Parisi.OddIteration.Assembly.Stage
public import Parisi.OddIteration.Assembly.Free
public import Parisi.OddIteration.Assembly.Pinned
public import Parisi.OddIteration.Assembly.Package

public section
namespace Parisi

theorem oddIterationPackage_of_leaves
    (hRank : oiRankStatement)
    (hScalars : oiScalarsStatement)
    (hReset : oiResetStatement)
    (hStop : oiStopStatement)
    (hFold : oiFoldStatement)
    (hJoin : oiJoinStatement)
    (hTreeInduction : oiTreeInductionStatement)
    (hBaseCost : oiBaseCostStatement)
    (hPowerCost : oiPowerCostStatement)
    (hBranch : oiBranchStatement)
    (hStepCost : oiStepCostStatement)
    (hLogX : oiLogXStatement)
    (hLogHBound : oiLogHBoundStatement)
    (hLogGBound : oiLogGBoundStatement)
    (hLogRadius : oiLogRadiusStatement)
    (hLogJBound : oiLogJBoundStatement)
    (hXiBound : oiXiBoundStatement)
    (hLogPin : oiLogPinStatement)
    (hPinBound : oiPinBoundStatement)
    (hBudget : oiBudgetStatement)
    (hVDepth : oiVDepthStatement)
    (hVRadius : oiVRadiusStatement)
    (hVRounding : oiVRoundingStatement)
    (hVScale : oiVScaleStatement)
    (hVWord : oiVWordStatement)
    (hVSite : oiVSiteStatement)
    (hVPins : oiVPinsStatement)
    (hVExtend : oiVExtendStatement)
    (hEProduct : oiEProductStatement)
    (hEDiagonal : oiEDiagonalStatement)
    (hERight : oiERightStatement)
    (hELeft : oiELeftStatement)
    (hERestoreOK : oiERestoreOKStatement)
    (hERestoreEval : oiERestoreEvalStatement)
    (hTPrefix : oiTPrefixStatement)
    (hTReplica : oiTReplicaStatement)
    (hTIntegrable : oiTIntegrableStatement)
    (hTExpect : oiTExpectStatement)
    (hTMeanSquare : oiTMeanSquareStatement)
    (hTQuadratic : oiTQuadraticStatement)
    (hTCauchy : oiTCauchyStatement)
    (hTForm : oiTFormStatement)
    (hTChainFirst : oiTChainFirstStatement)
    (hTEnergy : oiTEnergyStatement)
    (hTShift : oiTShiftStatement)
    (hTInvariant : oiTInvariantStatement)
    (hTPin : oiTPinStatement)
    (hFreeStable : oiFreeStableStatement)
    (hEmpty : oiEmptyStatement)
    (hCombineGood : oiCombineGoodStatement)
    (hCombineMass : oiCombineMassStatement)
    (hCombineValue : oiCombineValueStatement)
    (hCombineEval : oiCombineEvalStatement)
    (hStableLift : oiStableLiftStatement)
    (hEligible : oiEligibleStatement)
    (hChildren : oiChildrenStatement)
    (hLeftNext : oiLeftNextStatement)
    (hSigns : oiSignsStatement)
    (hOsc : oiOscStatement)
    (hWeightBound : oiWeightBoundStatement)
    (hFreeStop : oiFreeStopStatement)
    (hFreeResidual : oiFreeResidualStatement)
    (hWeakenForm : oiWeakenFormStatement)
    (hWeakenSignal : oiWeakenSignalStatement)
    (hKeepGood : oiKeepGoodStatement)
    (hContract : oiContractStatement)
    (hPinStop : oiPinStopStatement)
    (hPinResidual : oiPinResidualStatement)
    (hPinFinish : oiPinFinishStatement) :
    Contracts.OddIterationPackageStatement := by
  have control := oiControl_of_leaves hRank hReset hStop hScalars
  have tree := oiTree_of_subtree hRank
    (oiSubtree_of_induction hRank hFold hJoin hTreeInduction)
  have cost := oiCosts_of_leaves
    hBaseCost hPowerCost hBranch hStepCost hLogX hLogHBound hLogGBound hLogRadius hLogJBound
    hXiBound hLogPin hPinBound hBudget
  have env := oiEnvelope_of_leaves
    hVDepth hVRadius hVRounding hVScale hVWord hVSite hVPins hVExtend
  have ends := oiEnds_of_leaves
    hEProduct hEDiagonal hERight hELeft hERestoreOK hERestoreEval
  obtain ⟨form, lin, term⟩ := oiTerminal_of_leaves
    ⟨hTPrefix, hTReplica, hTIntegrable, hTExpect, hTMeanSquare, hTQuadratic, hTCauchy, hTForm,
    hTChainFirst, hTEnergy, hTShift, hTInvariant, hTPin⟩
  have merge := oiMerge_of_parts form lin hCombineGood hCombineMass hCombineValue hCombineEval
  have coll := oiCollect_of_merge hFreeStable hEmpty merge hStableLift
  have stage := oiStage_of_parts env cost hEligible hChildren hLeftNext
  have weights := hWeightBound hSigns hOsc hReset
  have fr := oiFreeRules_of_parts control cost stage term coll hSigns weights
    hFreeStop hFreeResidual oiFreePrefactor_of_cost
  have free := oiFreeRoot_of_rules fr tree ends cost weights oiFreeFinish_of_cost
  have keep := oiKeepWitness_of_bounds cost.1 hWeakenForm hWeakenSignal hKeepGood
  have pr := oiPinRules_of_parts control cost stage term coll hSigns keep hContract
    hPinStop hPinResidual
  have pin := oiPinRoot_of_rules pr tree cost hSigns hPinFinish
  exact oddIterationPackage_of_limits (oiFreeLimit_of_root stage.1 hScalars free)
    (oiPinLimit_of_root stage.1 hScalars ends pin)

end Parisi

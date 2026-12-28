module
public import Parisi.AuxPath.Assembly.Bridge
public import Parisi.AuxPath.Assembly.Tilt
public import Parisi.AuxPath.Assembly.Walk
public import Parisi.AuxPath.Assembly.Density
public import Parisi.AuxPath.Assembly.Smooth
public import Parisi.AuxPath.Assembly.Project
public import Parisi.AuxPath.Assembly.Moments
public import Parisi.AuxPath.Assembly.Levels
public import Parisi.AuxPath.Assembly.Sampling
public import Parisi.AuxPath.Assembly.Response
public import Parisi.AuxPath.Assembly.Tower
public import Parisi.AuxPath.Assembly.Aggregate
public import Parisi.AuxPath.Assembly.IP

public section
namespace Parisi

theorem auxPathPackage_of_leaves
    (hNormalize : auxPathNormalizeStatement)
    (hLocalDom : auxPathLocalDomStatement)
    (hIntegralJet : auxPathIntegralJetStatement)
    (hQuotient : auxPathQuotientStatement)
    (hTiltBounds : auxPathTiltBoundsStatement)
    (hRateBound : auxPathRateBoundStatement)
    (hStep : auxPathStepStatement)
    (hPosition : auxPathPositionStatement)
    (hTail : auxPathTailStatement)
    (hCurveMeas : auxPathCurveMeasStatement)
    (hDerivMeas : auxPathDerivMeasStatement)
    (hSpinJet : auxPathSpinJetStatement)
    (hCurveZero : auxPathCurveZeroStatement)
    (hCurveFamily : auxPathCurveFamilyStatement)
    (hCurveStep : auxPathCurveStepStatement)
    (hCons : auxPathConsStatement)
    (hSplit : auxPathSplitStatement)
    (hDensityStep : auxPathDensityStepStatement)
    (hDensityRoot : auxPathDensityRootStatement)
    (hWeightMeas : auxPathWeightMeasStatement)
    (hFlatZero : auxPathFlatZeroStatement)
    (hMassStep : auxPathMassStepStatement)
    (hWeightInt : auxPathWeightIntStatement)
    (hFlatStep : auxPathFlatStepStatement)
    (hAverageInt : auxPathAverageIntStatement)
    (hAverageJoin : auxPathAverageJoinStatement)
    (hSmExp : auxPathSmExpStatement)
    (hSmRatio : auxPathSmRatioStatement)
    (hSmLog : auxPathSmLogStatement)
    (hSmEnvelope : auxPathSmEnvelopeStatement)
    (hSmTranslate : auxPathSmTranslateStatement)
    (hSmUnder : auxPathSmUnderStatement)
    (hSmIterate : auxPathSmIterateStatement)
    (hSmAverage : auxPathSmAverageStatement)
    (hSmConvex : auxPathSmConvexStatement)
    (hSmShiftConvex : auxPathSmShiftConvexStatement)
    (hSmTerminal : auxPathSmTerminalStatement)
    (hSmCount : auxPathSmCountStatement)
    (hSmLift : auxPathSmLiftStatement)
    (hSmLinear : auxPathSmLinearStatement)
    (hSmSum : auxPathSmSumStatement)
    (hSmTangent : auxPathSmTangentStatement)
    (hSmQuadratic : auxPathSmQuadraticStatement)
    (hSmPotential : auxPathSmPotentialStatement)
    (hIPBase : auxPathIPBaseStatement)
    (hIPTest : auxPathIPTestStatement)
    (hIPMeas : auxPathIPMeasStatement)
    (hIPCouple : auxPathIPCoupleStatement)
    (hIPRegular : auxPathIPRegularStatement)
    (hIPFiber : auxPathIPFiberStatement)
    (hIPLipschitz : auxPathIPLipschitzStatement)
    (hIPOuter : auxPathIPOuterStatement)
    (hProjSigned : auxPathProjSignedStatement)
    (hProjPerm : auxPathProjPermStatement)
    (hProjGaugeLaw : auxPathProjGaugeLawStatement)
    (hProjGaugeAction : auxPathProjGaugeActionStatement)
    (hProjEdges : auxPathProjEdgesStatement)
    (hProjShiftAction : auxPathProjShiftActionStatement)
    (hProjLog : auxPathProjLogStatement)
    (hProjNormalize : auxPathProjNormalizeStatement)
    (hProjTilt : auxPathProjTiltStatement)
    (hProjProduct : auxPathProjProductStatement)
    (hProjDensity : auxPathProjDensityStatement)
    (hProjCurvature : auxPathProjCurvatureStatement)
    (hProjVolume : auxPathProjVolumeStatement)
    (hProjLinear : auxPathProjLinearStatement)
    (hProjMean : auxPathProjMeanStatement)
    (hProjCenter : auxPathProjCenterStatement)
    (hProjExpand : auxPathProjExpandStatement)
    (hProjBlocks : auxPathProjBlocksStatement)
    (hProjRow : auxPathProjRowStatement)
    (hProjSum : auxPathProjSumStatement)
    (hProjReturn : auxPathProjReturnStatement)
    (hSpinCurve : auxPathSpinCurveStatement)
    (hSpinControl : auxPathSpinControlStatement)
    (hSpinMean : auxPathSpinMeanStatement)
    (hSpinLaw : auxPathSpinLawStatement)
    (hSpinVariance : auxPathSpinVarianceStatement)
    (hSpinTerminal : auxPathSpinTerminalStatement)
    (hSpinFamily : auxPathSpinFamilyStatement)
    (hRateSum : auxPathRateSumStatement)
    (hSpinStep : auxPathSpinStepStatement)
    (hStepMono : auxPathStepMonoStatement)
    (hVarianceStep : auxPathVarianceStepStatement)
    (hMove : auxPathMoveStatement)
    (hLine : auxPathLineStatement)
    (hBasis : auxPathBasisStatement)
    (hLevelIDs : auxPathLevelIDsStatement)
    (hVarianceForm : auxPathVarianceFormStatement)
    (hLevelForm : auxPathLevelFormStatement)
    (hComplement : auxPathComplementStatement)
    (hTraceBound : auxPathTraceBoundStatement)
    (hSampSpin : auxPathSampSpinStatement)
    (hSampGrowth : auxPathSampGrowthStatement)
    (hSampEnvelope : auxPathSampEnvelopeStatement)
    (hSampAlign : auxPathSampAlignStatement)
    (hSampMarked : auxPathSampMarkedStatement)
    (hSampMeas : auxPathSampMeasStatement)
    (hSampUnit : auxPathSampUnitStatement)
    (hSampFubini : auxPathSampFubiniStatement)
    (hRespWeight : auxPathRespWeightStatement)
    (hRespMean : auxPathRespMeanStatement)
    (hRespSplit : auxPathRespSplitStatement)
    (hRespCollapse : auxPathRespCollapseStatement)
    (hRespRatio : auxPathRespRatioStatement)
    (hRespDeriv : auxPathRespDerivStatement)
    (hRespDom : auxPathRespDomStatement)
    (hRespReplica : auxPathRespReplicaStatement)
    (hRespFubini : auxPathRespFubiniStatement)
    (hWalkScale : auxPathWalkScaleStatement)
    (hLinear : auxPathLinearStatement)
    (hNext : auxPathNextStatement)
    (hPrefix : auxPathPrefixStatement)
    (hPrefixRegular : auxPathPrefixRegularStatement)
    (hProjectMean : auxPathProjectMeanStatement)
    (hEnergyStep : auxPathEnergyStepStatement)
    (hEnergySum : auxPathEnergySumStatement)
    (hExpectedRate : auxPathExpectedRateStatement)
    (hRateRec : auxPathRateRecStatement)
    (hEndpoints : auxPathEndpointsStatement)
    (hTelescope : auxPathTelescopeStatement)
    (hMeanSum : auxPathMeanSumStatement)
    (hPrefixJoint : auxPathPrefixJointStatement)
    (hJumpAverage : auxPathJumpAverageStatement)
    (hPairAverage : auxPathPairAverageStatement)
    (hJumpIntegrate : auxPathJumpIntegrateStatement)
    (hJumpTotal : auxPathJumpTotalStatement)
    (hPairIntegrate : auxPathPairIntegrateStatement)
    (hProjectorForm : auxPathProjectorFormStatement)
    (hSpinTrace : auxPathSpinTraceStatement)
    (hTraceMean : auxPathTraceMeanStatement)
    (hReplicaInt : auxPathReplicaIntStatement)
    (hReplicaSum : auxPathReplicaSumStatement)
    (hCollect : auxPathCollectStatement)
    (hIPLevels : auxPathIPLevelsStatement)
    (hIPNodes : auxPathIPNodesStatement)
    (hIPSplit : auxPathIPSplitStatement)
    (hIPForest : auxPathIPForestStatement)
    (hIPLabels : auxPathIPLabelsStatement)
    (hIPNormalize : auxPathIPNormalizeStatement)
    (hIPWeightMeas : auxPathIPWeightMeasStatement)
    (hIPWeightLaw : auxPathIPWeightLawStatement)
    (hIPVertex : auxPathIPVertexStatement)
    (hIPEdge : auxPathIPEdgeStatement)
    (hIPMarks : auxPathIPMarksStatement)
    (hIPCoord : auxPathIPCoordStatement)
    (hIPNoiseJoin : auxPathIPNoiseJoinStatement)
    (hIPNoiseMatch : auxPathIPNoiseMatchStatement)
    (hIPMoment : auxPathIPMomentStatement)
    (hIPImage : auxPathIPImageStatement)
    (hIPDonorLog : auxPathIPDonorLogStatement)
    (hIPUniform : auxPathIPUniformStatement)
    (hIPAdd : auxPathIPAddStatement)
    (hIPEnergy : auxPathIPEnergyStatement)
    (hIPFubini : auxPathIPFubiniStatement)
    (hIPRecursion : auxPathIPRecursionStatement)
    (hIPMult : auxPathIPMultStatement)
    (hIPTerminal : auxPathIPTerminalStatement)
    (hIPFactor : auxPathIPFactorStatement)
    (hIPProject : auxPathIPProjectStatement)
    (hIPDonorMark : auxPathIPDonorMarkStatement)
    (hIPQuotient : auxPathIPQuotientStatement)
    (hIPRetained : auxPathIPRetainedStatement)
    : Contracts.AuxPathPackageStatement := by
  have tilt := auxPathTilt_of_leaves
    hNormalize hLocalDom hIntegralJet hQuotient hTiltBounds
    hRateBound
  have walk := auxPathWalk_of_leaves
    hNormalize hStep hPosition hTail hCurveMeas
    hDerivMeas hSpinJet hCurveZero hCurveFamily hCurveStep
    tilt
  obtain ⟨flat, avg⟩ := auxPathDensity_of_leaves
    hCons hSplit hDensityStep hDensityRoot hWeightMeas
    hFlatZero hMassStep hWeightInt hFlatStep hAverageInt
    hAverageJoin hPosition hNormalize hStep
  have smooth := auxPathSmooth_of_leaves
    hSmExp hSmRatio hSmLog hSmEnvelope hSmTranslate
    hSmUnder hSmIterate hSmAverage hSmConvex hSmShiftConvex
    hSmTerminal hSmCount hSmLift hSmLinear hSmSum
    hSmTangent hSmQuadratic hSmPotential
  have projection := auxPathProj_of_steps
    hProjSigned hProjPerm hProjGaugeLaw hProjGaugeAction hProjEdges
    hProjShiftAction hProjLog hProjNormalize hProjTilt hProjProduct
    hProjDensity hProjCurvature hProjVolume hProjLinear hProjMean
    hProjCenter hProjExpand hProjBlocks hProjRow hProjSum
    hProjReturn
  have mom := auxPathMoments_of_leaves
    hSpinCurve hSpinControl hSpinMean hSpinLaw hSpinVariance
    hSpinTerminal hSpinFamily hRateSum hSpinStep hStepMono
    hVarianceStep hNormalize hTiltBounds tilt hStep
    hDerivMeas hSpinJet walk flat
  have levels := auxPathLevels_of_leaves
    hMove hLine hBasis hLevelIDs hVarianceForm
    hLevelForm hComplement hTraceBound
  have sampling := auxPathSampling_of_leaves
    hSampSpin hSampGrowth hSampEnvelope hSampAlign hSampMarked
    hSampMeas hSampUnit hSampFubini
  have resp := auxPathResponse_of_leaves
    hRespWeight hRespMean hRespSplit hRespCollapse hRespRatio
    hRespDeriv hRespDom hRespReplica hRespFubini
  have tower := auxPathTower_of_leaves
    hWalkScale hLinear hNext hPrefix hPrefixRegular
    hProjectMean hEnergyStep hEnergySum hExpectedRate hRateRec
    hEndpoints hTelescope hPosition hWeightMeas hWeightInt
    flat
  have aggregate := auxPathAggregate_of_leaves
    hMeanSum hPrefixJoint hJumpAverage hPairAverage hJumpIntegrate
    hJumpTotal hPairIntegrate hProjectorForm hSpinTrace hTraceMean
    hReplicaInt hReplicaSum hCollect
  have transport := auxPathIP_of_leaves
    hIPBase hIPTest hIPMeas hIPCouple hIPRegular
    hIPFiber hIPLipschitz hIPOuter hIPLevels hIPNodes
    hIPSplit hIPForest hIPLabels hIPNormalize hIPWeightMeas
    hIPWeightLaw hIPVertex hIPEdge hIPMarks hIPCoord
    hIPNoiseJoin hIPNoiseMatch hIPMoment hIPImage hIPDonorLog
    hIPUniform hIPAdd hIPEnergy hIPFubini hIPRecursion
    hIPMult hIPTerminal hIPFactor hIPProject hIPDonorMark
    hIPQuotient hIPRetained
  exact auxPathPackage_of_steps smooth transport walk avg sampling projection mom levels
    tower resp aggregate

end Parisi

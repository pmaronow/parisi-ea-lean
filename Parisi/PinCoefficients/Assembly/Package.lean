module
public import Parisi.PinCoefficients.Assembly.Selector
public import Parisi.PinCoefficients.Assembly.Basic
public import Parisi.PinCoefficients.Assembly.Translate
public import Parisi.PinCoefficients.Assembly.Grid
public import Parisi.PinCoefficients.Assembly.Moment
public import Parisi.PinCoefficients.Assembly.Expansion
public import Parisi.PinCoefficients.Assembly.Integration
public import Parisi.PinCoefficients.Assembly.Conclusion
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem PinCoefficientsPackage_of_leaves
    (hOneDiff : PCOneDiffStatement) (hTensor : PCTensorStatement) (hMass : PCMassStatement)
    (hBox : PCBoxStatement) (hAction : PCActionStatement) (hIsolate : PCIsolateStatement)
    (hDiffNorm : PCDiffNormStatement) (hDivisor : PCDivisorStatement)
    (hExtra : PCExtraStatement) (hAdditive : PCAdditiveStatement)
    (hNumeratorMeas : PCNumeratorMeasStatement) (hValue : PCValueStatement)
    (hLikelihood : PCLikelihoodStatement) (hStarCount : PCStarCountStatement)
    (hUnionCount : PCUnionCountStatement) (hRealPart : PCRealPartStatement)
    (hGridScalar : PCGridScalarStatement) (hGridTensor : PCGridTensorStatement)
    (hGridAmbient : PCGridAmbientStatement)
    (hGridChangeVariables : PCGridChangeVariablesStatement)
    (hGridRange : PCGridRangeStatement) (hGridScale : PCGridScaleStatement)
    (hGridEighth : PCGridEighthStatement) (hGridCauchy : PCGridCauchyStatement)
    (hGridProduct : PCGridProductStatement) (hGridCost : PCGridCostStatement)
    (hGridInactive : PCGridInactiveStatement) (hGridSupport : PCGridSupportStatement)
    (hGridLocal : PCGridLocalStatement) (hGridInvariant : PCGridInvariantStatement)
    (hGridReplica : PCGridReplicaStatement) (hGridBoltzmann : PCGridBoltzmannStatement)
    (hGridChange : PCGridChangeStatement) (hGridEnvelope : PCGridEnvelopeStatement)
    (hGridCompare : PCGridCompareStatement) (hGridPrefactor : PCGridPrefactorStatement)
    (hGridExponent : PCGridExponentStatement)
    (hMomAtom : PCMomAtomStatement) (hMomBoltzmann : PCMomBoltzmannStatement)
    (hMomCondition : PCMomConditionStatement) (hMomErase : PCMomEraseStatement)
    (hMomNormalize : PCMomNormalizeStatement) (hMomFlip : PCMomFlipStatement)
    (hMomReindex : PCMomReindexStatement) (hMomEnergy : PCMomEnergyStatement)
    (hMomSupport : PCMomSupportStatement) (hMomSize : PCMomSizeStatement)
    (hMomGaussian : PCMomGaussianStatement) (hMomExponential : PCMomExponentialStatement)
    (hMomCut : PCMomCutStatement) (hMomLimit : PCMomLimitStatement)
    (hMomJensen : PCMomJensenStatement) (hMomIntegral : PCMomIntegralStatement)
    (hExpShift : PCExpShiftStatement) (hExpFiber : PCExpFiberStatement)
    (hExpNorm : PCExpNormStatement) (hExpRatio : PCExpRatioStatement)
    (hExpDegree : PCExpDegreeStatement) (hExpProduct : PCExpProductStatement)
    (hExpGeometric : PCExpGeometricStatement) (hExpStable : PCExpStableStatement)
    (hExpCollect : PCExpCollectStatement) (hExpEvaluate : PCExpEvaluateStatement)
    (hExpMax : PCExpMaxStatement) (hExpAmplitude : PCExpAmplitudeStatement)
    (hExpScaling : PCExpScalingStatement) (hExpCardinal : PCExpCardinalStatement)
    (hExpBound : PCExpBoundStatement)
    (hFieldDensity : PCFieldDensityStatement) (hInvariant : PCInvariantStatement)
    (hRegular : PCRegularStatement) (hWeightSquare : PCWeightSquareStatement)
    (hWeightedCS : PCWeightedCSStatement) (hSumMajor : PCSumMajorStatement)
    (hFieldWord : PCFieldWordStatement) (hSumField : PCSumFieldStatement)
    (hCoeffDom : PCCoeffDomStatement) (hLow : PCLowStatement) (hDominate : PCDominateStatement)
    (hShiftMeas : PCShiftMeasStatement) (hResidual : PCResidualStatement)
    (hDecay : PCDecayStatement) (hPenaltyExp : PCPenaltyExpStatement) (hCubic : PCCubicStatement)
    (hAbsorb : PCAbsorbStatement) (hCancel : PCCancelStatement) :
    PinCoefficientsPackageStatement := by
  intro single like removal gaussian scales geometry
  have basic := PCBasic_of_steps
    hExtra hAdditive hNumeratorMeas hValue hLikelihood
  have incidentCard := PCIncident_of_geometry geometry hStarCount hUnionCount
  have normal := PCNormal_of_gaussian gaussian hRealPart
  have translate := PCGridTranslate_of_steps
    hGridScalar hGridTensor hGridAmbient hGridChangeVariables
  have grid := PCGrid_of_steps basic incidentCard normal translate single like removal geometry
    hGridRange hGridScale hGridEighth hGridCauchy hGridProduct hGridCost hGridInactive
    hGridSupport hGridLocal hGridInvariant hGridReplica hGridBoltzmann hGridChange hGridEnvelope
    hGridCompare hGridPrefactor hGridExponent
  have moments := PCMoment_of_steps basic incidentCard normal like
    hMomAtom hMomBoltzmann hMomCondition hMomErase hMomNormalize hMomFlip hMomReindex hMomEnergy
    hMomSupport hMomSize hMomGaussian hMomExponential hMomCut hMomLimit hMomJensen hMomIntegral
  have expansion := PCExpansion_of_leaves
    hExpShift hExpFiber hExpNorm hExpRatio hExpDegree hExpProduct hExpGeometric hExpStable
    hExpCollect hExpEvaluate hExpMax hExpAmplitude hExpScaling hExpCardinal hExpBound
  have integrated := PCIntegrated_of_steps basic translate moments expansion hGridCauchy
    hFieldDensity hInvariant hRegular hWeightSquare hWeightedCS hSumMajor hFieldWord hSumField
    hCoeffDom hLow hDominate hShiftMeas hResidual
  have selector := PCDifferenceBound_of_steps
    hOneDiff hTensor hBox hMass hAction hIsolate hDiffNorm hDivisor
  have bounds := PCScale_of_steps scales hGridRange hDecay
  have arithmetic := PCArithmetic_of_steps hPenaltyExp hCubic hAbsorb hCancel
  exact PinCoefficients_of_bounds grid integrated (PCCompare_of_integrated integrated)
    selector bounds arithmetic

end Parisi

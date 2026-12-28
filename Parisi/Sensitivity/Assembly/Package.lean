module
public import Parisi.Packages.Interface
public import Parisi.Sensitivity.Assembly.Basic
public import Parisi.Sensitivity.Assembly.Path
public import Parisi.Sensitivity.Assembly.Energy
public import Parisi.Sensitivity.Assembly.Row
public import Parisi.Sensitivity.Assembly.Site

@[expose] public section
namespace Parisi
open Contracts

theorem sensitivity_of_estimates
    (hEnergy : SensEnergyStatement)
    (hField : SensFieldStatement)
    (hSite : SensSiteStatement)
    (hRow : SensRowStatement) :
    SensitivityStatement := by
  intro p V _ _ _ C K K' hv hv' hr hr'
  refine ⟨hEnergy p V C K K' hv hv' hr hr', hRow p V K hv, ?_⟩
  intro ψ ho hl
  exact ⟨hSite p V K hv ψ ho hl, hField p V K K' ψ ho hl⟩

theorem sensitivityPackage_of_leaves
    (hSigns : SensSignsStatement)
    (hWeights : SensWeightsStatement)
    (hFiniteLaw : SensFiniteLawStatement)
    (hMoments : SensMomentsStatement)
    (hRefresh : SensRefreshStatement)
    (hSliceStep : SensSliceStepStatement)
    (hMagRegularStep : SensMagRegularStepStatement)
    (hAxis : SensAxisStatement)
    (hQuotient : SensQuotientStatement)
    (hMagDiffStep : SensMagDiffStepStatement)
    (hScalar : SensScalarStatement)
    (hIBPStep : SensIBPStepStatement)
    (hLinearIBPStep : SensLinearIBPStepStatement)
    (hOddBound : SensOddBoundStatement)
    (hSiteIntegrableStep : SensSiteIntegrableStepStatement)
    (hExpandPoint : SensExpandPointStatement)
    (hExpandFieldStep : SensExpandFieldStepStatement)
    (hLinearTest : SensLinearTestStatement)
    (hFieldTest : SensFieldTestStatement)
    (hGaugeSizeStep : SensGaugeSizeStepStatement)
    (hAvgRegularStep : SensAvgRegularStepStatement)
    (hCovRegularStep : SensCovRegularStepStatement)
    (hGaugeBoundedStep : SensGaugeBoundedStepStatement)
    (hTruncateStep : SensTruncateStepStatement)
    (hGaugeMomentsStep : SensGaugeMomentsStepStatement)
    (hTotalVariance : SensTotalVarianceStatement)
    (hCovPositive : SensCovPositiveStatement)
    (hCSStep : SensCSStepStatement)
    (hFixedPointDiffStep : SensFixedPointDiffStepStatement)
    (hFixedDiffStep : SensFixedDiffStepStatement)
    (hDelta : SensDeltaStatement)
    (hFieldScale : SensFieldScaleStatement)
    (hAffine : SensAffineStatement)
    (hMovingDiffStep : SensMovingDiffStepStatement)
    (hExplicitStep : SensExplicitStepStatement)
    (hMoveScale : SensMoveScaleStatement)
    (hLawSq : SensLawSqStatement)
    (hRealizedStep : SensRealizedStepStatement)
    (hMultiplicity : SensMultiplicityStatement)
    (hDoubleStep : SensDoubleStepStatement)
    (hEdgeValue : SensEdgeValueStatement)
    (hEdgeQ : SensEdgeQStatement)
    (hNormEndStep : SensNormEndStepStatement)
    (hNormSegment : SensNormSegmentStatement)
    (hEnergySumStep : SensEnergySumStepStatement)
    (hEnergyEndStep : SensEnergyEndStepStatement)
    (hEnergyScale : SensEnergyScaleStatement)
    (hIdentityStep : SensIdentityStepStatement)
    (hReplicaSite : SensReplicaSiteStatement)
    (hReplicaSumStep : SensReplicaSumStepStatement)
    (hRowSumStep : SensRowSumStepStatement)
    (hDeviation : SensDeviationStatement)
    (hColumns : SensColumnsStatement)
    (hColumnSumStep : SensColumnSumStepStatement)
    (hRestrict : SensRestrictStatement)
    (hProjectionStep : SensProjectionStepStatement)
    (hPinEnergyStep : SensPinEnergyStepStatement)
    (hSplitPartition : SensSplitPartitionStatement)
    (hRatioStep : SensRatioStepStatement)
    (hRatioMeas : SensRatioMeasStatement)
    (hPinDiffStep : SensPinDiffStepStatement)
    (hLogIntegrableStep : SensLogIntegrableStepStatement)
    (hFubini : SensFubiniStatement)
    (hResponseStep : SensResponseStepStatement)
    (hFieldLaw : SensFieldLawStatement)
    (hResponseMeas : SensResponseMeasStatement)
    (hResponseIntStep : SensResponseIntStepStatement)
    (hRecombineStep : SensRecombineStepStatement)
    (hMeanResponse : SensMeanResponseStatement) :
    SensitivityPackageStatement := by
  intro hGaussian hSpinKernel hReplicas hGauge hBrascamp hProfile
  have hSlice := sensSlice_of_steps hSliceStep hRefresh
  have hMagRegular := sensMagRegular_of_steps hMagRegularStep hSigns hWeights hMoments
  have hMagDiff := sensMagDiff_of_steps hMagDiffStep hAxis hQuotient hSigns hWeights
  have hIBP := sensIBP_of_steps hIBPStep hSlice hMagRegular hMagDiff hScalar hGaussian
  have hLinearIBP := sensLinearIBP_of_steps hLinearIBPStep hMagRegular hIBP
  have hSiteIntegrable := sensSiteIntegrable_of_steps hSiteIntegrableStep hMoments hMagRegular
    hOddBound
  have hExpandField := sensExpandField_of_steps hExpandFieldStep hExpandPoint hFiniteLaw
    hSpinKernel hSiteIntegrable
  have hGaugeSize := sensGaugeSize_of_steps hGaugeSizeStep hSigns
  have hAvgRegular := sensAvgRegular_of_steps hAvgRegularStep hWeights hGaugeSize hMoments
  have hCovRegular := sensCovRegular_of_steps hCovRegularStep hWeights hGaugeSize hMoments
    hAvgRegular
  have hGaugeBounded := sensGaugeBounded_of_steps hGaugeBoundedStep hGauge
  have hTruncate := sensTruncate_of_steps hTruncateStep hGaugeBounded hWeights
  have hGaugeMoments := sensGaugeMoments_of_steps hGaugeMomentsStep hTruncate hGaugeSize hMoments
  have hVariance := sensVariance_of_steps hTotalVariance hAvgRegular hCovRegular hGaugeMoments
    hGauge hBrascamp
  have hCS := sensCS_of_steps hCSStep hWeights hCovPositive hCovRegular hVariance
  have hFixedPointDiff := sensFixedPointDiff_of_steps hFixedPointDiffStep hQuotient
  have hFixedDiff := sensFixedDiff_of_steps hFixedDiffStep hFixedPointDiff hMoments hLinearTest
    hAvgRegular hCovRegular
  have hFixedBound := sensFixedBound_of_steps hFixedDiff hCS sensSegment hLinearTest
  have hField := sensField_of_steps hExpandField hFieldTest hOddBound hFixedBound hDelta
    hFieldScale
  have hMovingDiff := sensMovingDiff_of_steps hMovingDiffStep hFixedDiff hLinearTest hLinearIBP
    hAffine
  have hExplicit := sensExplicit_of_steps hExplicitStep hMagRegular hLinearIBP
  have hMovingBound := sensMovingBound_of_steps hMovingDiff sensSegment hMoveScale hCS
    hLinearTest hExplicit
  have hRealized := sensRealized_of_steps hRealizedStep hSigns hFiniteLaw hLawSq hSpinKernel
  have hDouble := sensDouble_of_steps hDoubleStep hMultiplicity
  have hNormEnd := sensNormEnd_of_steps hNormEndStep hDouble hEdgeValue
  have hEnergySum := sensEnergySum_of_steps hEnergySumStep hDouble hEdgeValue hEdgeQ hRealized
    hLinearIBP
  have hEnergyEnd := sensEnergyEnd_of_steps hEnergyEndStep hEnergySum hProfile
  have hEnergy := sensEnergy_of_steps hNormEnd hNormSegment hMovingBound hEnergyEnd hDelta
    hEnergyScale
  have hIdentity := sensIdentity_of_steps hIdentityStep hExpandField hIBP
  have hReplicaSum := sensReplicaSum_of_steps hReplicaSumStep hReplicaSite hReplicas hLawSq
    hSigns
  have hRowSum := sensRowSum_of_steps hRowSumStep hReplicaSum hRealized
  have hRow := sensRow_of_steps hIdentity hRowSum hDeviation hMagRegular
  have hColumnSum := sensColumnSum_of_steps hColumnSumStep hColumns
  have hProjection := sensProjection_of_steps hProjectionStep hColumns hRestrict
  have hPinEnergy := sensPinEnergy_of_steps hPinEnergyStep hColumnSum
  have hRatio := sensRatio_of_steps hRatioStep hPinEnergy hSplitPartition hFiniteLaw hSpinKernel
  have hPinDiff := sensPinDiff_of_steps hPinDiffStep hAxis hSpinKernel
  have hLogIntegrable := sensLogIntegrable_of_steps hLogIntegrableStep hPinDiff hMagRegular
    hMoments hSpinKernel
  have hLogFormula := sensLogFormula_of_steps hProjection hRatio hRatioMeas hFiniteLaw
    hSpinKernel hLogIntegrable hFubini
  have hResponse := sensResponse_of_steps hResponseStep hLogFormula hPinDiff hMagRegular
    hLogIntegrable
  have hResponseInt := sensResponseInt_of_steps hResponseIntStep hMagRegular hResponseMeas
    hOddBound
  have hRecombine := sensRecombine_of_steps hRecombineStep hRefresh hSiteIntegrable hFieldLaw
    hMagRegular hResponseMeas hOddBound
  have hSite := sensSite_of_steps hExpandField hMeanResponse hResponse hResponseInt hRecombine
  exact sensitivity_of_estimates hEnergy hField hSite hRow

end Parisi

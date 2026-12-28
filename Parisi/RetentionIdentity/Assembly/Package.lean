module
public import Parisi.RetentionIdentity.Assembly.Sampling
public import Parisi.RetentionIdentity.Assembly.Statistics
public import Parisi.RetentionIdentity.Assembly.Finite
public import Parisi.RetentionIdentity.Assembly.Transport
public import Parisi.RetentionIdentity.Assembly.Addition
public import Parisi.RetentionIdentity.Assembly.Edges
public import Parisi.RetentionIdentity.Assembly.Scale
public import Parisi.RetentionIdentity.Assembly.Derivative
public import Parisi.RetentionIdentity.Assembly.Bounds
public import Parisi.RetentionIdentity.Assembly.Endpoints
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem riIdentity_of_parts (stats : riStatisticsStatement) (bound : riIncrementBoundStatement)
    (diff : riDerivativeStatement) (integ : riIntegratedStatement) : RetentionIdentityStatement := by
  intro p
  obtain ⟨B, hB, h⟩ := bound p
  refine ⟨B, hB, ?_⟩
  intro V _ _ _ K hK
  refine ⟨h V K hK, ?_, integ p V K hK⟩
  intro a ha
  exact ⟨stats.1 V a ha.1, stats.2.1 V K hK a ha.1, stats.2.2.1 V K hK a ha.1,
    stats.2.2.2 V K hK a ha.1, diff p V K hK a ha⟩

theorem retentionIdentityPackage_of_leaves
    (hMassProduct : riMassProductStatement)
    (hMassOne : riMassOneStatement)
    (hPairSplit : riPairSplitStatement)
    (hFactorStep : riFactorStepStatement)
    (hPairExpectation : riPairExpectationStatement)
    (hMarkFirstStep : riMarkFirstStepStatement)
    (hMarkSecondStep : riMarkSecondStepStatement)
    (hBias : riBiasStatement)
    (hBiasOneStep : riBiasOneStepStatement)
    (hLinearMeanStep : riLinearMeanStepStatement)
    (hCrossStep : riCrossStepStatement)
    (hSquareStep : riSquareStepStatement)
    (hCenterStep : riCenterStepStatement)
    (hEncoding : riEncodingStatement)
    (hEmptyStep : riEmptyStepStatement)
    (hFieldMeanStep : riFieldMeanStepStatement)
    (hEdgeEquiv : riEdgeEquivStatement)
    (hColumnStep : riColumnStepStatement)
    (hNoise : riNoiseStatement)
    (hPartitionStep : riPartitionStepStatement)
    (hErasedStep : riErasedStepStatement)
    (hProductRule : riProductRuleStatement)
    (hSignedPairStep : riSignedPairStepStatement)
    (hWeightSumStep : riWeightSumStepStatement)
    (hSignTest : riSignTestStatement)
    (hPairRangeStep : riPairRangeStepStatement)
    (hSpinSumStep : riSpinSumStepStatement)
    (hMomentStep : riMomentStepStatement)
    (hFiber : riFiberStatement)
    (hCountStep : riCountStepStatement)
    (hOrderedStep : riOrderedStepStatement)
    (hCorrectionStep : riCorrectionStepStatement)
    (hFirstBoundsStep : riFirstBoundsStepStatement)
    (hMidpointStep : riMidpointStepStatement)
    (hChainStep : riChainStepStatement)
    (hVarianceSign : riVarianceSignStatement)
    (hScalePath : riScalePathStatement)
    (hProductSum : riProductSumStatement)
    (hNegativeScale : riNegativeScaleStatement)
    (hGaussianSquare : riGaussianSquareStatement)
    (hEllBounds : riEllBoundsStatement)
    (hBaseStep : riBaseStepStatement)
    (hSiteBoundsStep : riSiteBoundsStepStatement)
    (hBarBoundsStep : riBarBoundsStepStatement)
    (hDrop : riDropStatement)
    (hExtendStep : riExtendStepStatement)
    (hNormalizePressure : riNormalizePressureStatement)
    (hIncrementPoint : riIncrementPointStatement)
    (hPositiveSum : riPositiveSumStatement)
    (hAffine : riAffineStatement)
    (hScaledMeanStep : riScaledMeanStepStatement)
    (hSmallStep : riSmallStepStatement)
    (hFullMassStep : riFullMassStepStatement)
    (hSqueeze : riSqueezeStatement)
    (hBoundedDerivative : riBoundedDerivativeStatement)
    (hFTC : riFTCStatement) :
    RetentionIdentityPackageStatement := by
  intro _ spin prof conc
  have sampling := riSampling_of_leaves hMassProduct hMassOne hPairSplit hFactorStep
    hPairExpectation hMarkFirstStep hMarkSecondStep hBias hBiasOneStep
  have stats := riStatistics_of_leaves sampling hLinearMeanStep hCrossStep hSquareStep
    hCenterStep hEncoding
  have fin := riFinite_of_leaves hEmptyStep hFieldMeanStep spin prof
  have rel := riRelabel_of_leaves fin hEdgeEquiv hColumnStep hNoise hPartitionStep hErasedStep
  have add := riAddition_of_leaves sampling fin rel hProductRule hSignedPairStep hWeightSumStep
  have edges := riEdges_of_leaves spin fin hSignTest hPairRangeStep hSpinSumStep hMomentStep
    hFiber hCountStep hOrderedStep hCorrectionStep hFirstBoundsStep
  have scale := riScaleDerivative_of_leaves fin edges conc hMidpointStep hChainStep
    hVarianceSign hScalePath
  have diff := riDerivative_of_leaves add scale hProductSum hNegativeScale
  have bounds := riBounds_of_leaves fin edges hGaussianSquare hEllBounds hBaseStep
    hSiteBoundsStep hBarBoundsStep hDrop hExtendStep hNormalizePressure hIncrementPoint
  have integ := riIntegrated_of_leaves fin stats rel bounds add scale hProductSum diff
    hPositiveSum hAffine hScaledMeanStep hSmallStep hFullMassStep hSqueeze hBoundedDerivative hFTC
  exact riIdentity_of_parts stats bounds.2 diff integ

end Parisi

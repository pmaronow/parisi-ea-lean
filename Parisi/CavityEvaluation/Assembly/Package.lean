module
public import Parisi.CavityEvaluation.Assembly.Moments
public import Parisi.CavityEvaluation.Assembly.Fiber
public import Parisi.CavityEvaluation.Assembly.Sample
public import Parisi.CavityEvaluation.Assembly.Limit
public import Parisi.Packages.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

theorem cePackage_of_leaves
    (block : ceBlockMeasurableStatement)
    (product : ceProductMeasurableStatement)
    (bindTest : ceBindStatement)
    (oneLaw : ceOneLawStatement)
    (ratio : ceRatioStatement)
    (expBounds : ceExpBoundsStatement)
    (signedExp : ceSignedStatement)
    (raw : ceRawFormulaStatement)
    (normalized : ceNormalizedStatement)
    (tangent : ceTangentStatement)
    (line : ceIntegrateLineStatement)
    (logs : ceLogBoundsStatement)
    (empirical : ceEmpiricalStatement)
    (avg : ceAverageIntegralStatement)
    (varianceScale : ceVarianceScaleStatement)
    (gap : ceLogGapStatement)
    (young : ceYoungStatement)
    (dominate : ceDominateStatement)
    (integrateYoung : ceIntegrateYoungStatement)
    (errorMeas : ceErrorMeasurableStatement)
    (integratedGap : ceIntegratedGapStatement) :
    CavityEvaluationPackageStatement := by
  intro approximation _ replicasInput
  have tr := ceTransfer_of_bind bindTest
  have gaussianMoment := ceBlockExp_of_oneLaw block oneLaw ceScalarExp_of_mgf
    ceProjection_of_map ceMeanMeasurable_of_kernel
  have signedMoment := ceExpMixture_of_transfer block product replicasInput tr
    ceProjection_of_map gaussianMoment
  have budget := ceEnvelopeMixture_of_exp signedMoment
  have unitBounds := ceUnitBounds_of_ratio ratio expBounds
  have squares := ceMeanSquares_of_tangent unitBounds tangent line
  have fiber := ceFiber_of_meanSquares expBounds unitBounds signedExp raw normalized squares logs
  have sample := ceSampleBounds_of_empirical empirical fiber
  have varBound := ceSampleVariance_of_scale avg ceAverageL2_of_sum varianceScale unitBounds
  have scaled := ceScaledLog_of_young gap young
  have err := ceFiberError_of_variance fiber sample avg varBound ceLogMeasurable_of_continuity
    dominate scaled integrateYoung
  have limitMeas := ceLimitMeasurable_of_mean ceMeanMeasurable_of_kernel
  have limitData := ceLimitData_of_fiber fiber limitMeas dominate
  have bound := ceIntegratedError_of_fiber err product replicasInput ceMeanMeasurable_of_kernel
    ceLogMeasurable_of_continuity limitMeas errorMeas dominate
  have sub := ceCavitySubstitution_of_transfer block product replicasInput tr
    ceLogMeasurable_of_continuity sample ceEuclideanProjection_of_map
  have rate := ceEvaluationRate_of_substitution budget limitData bound sub integratedGap
  exact ceEvaluation_of_rate approximation rate ceConvergence_of_squeeze

end Parisi

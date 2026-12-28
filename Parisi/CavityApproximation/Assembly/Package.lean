module
public import Parisi.Packages.Interface
public import Parisi.CavityApproximation.Assembly.Moments
public import Parisi.CavityApproximation.Assembly.Kernel
public import Parisi.CavityApproximation.Assembly.Selection
public import Parisi.CavityApproximation.Assembly.Square
public import Parisi.CavityApproximation.Assembly.Rate
public import Parisi.CavityApproximation.Assembly.Continuity
public import Parisi.CavityApproximation.Assembly.Shape
public import Parisi.CavityApproximation.Assembly.FiniteDerivative
public import Parisi.CavityApproximation.Assembly.LimitDerivative

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caApproximation_of_parts (rate : caRateStatement) (cont : caContinuousStatement)
    (shape : caShapeStatement) (smooth : caSmoothStatement) : CavityApproximationStatement := by
  intro p C hC
  refine ⟨cont p C hC, ?_⟩
  intro P hP
  obtain ⟨ht, hr⟩ := rate p C hC P hP
  obtain ⟨hb, he⟩ := shape p C hC P hP
  exact ⟨ht, hr, hb, he, smooth p C hC P hP⟩

theorem cavityApproximationPackage_of_leaves
    (hRatio : caRatioStatement)
    (hCoordinate : caCoordinateStatement)
    (hReciprocal : caReciprocalStatement)
    (hJensen : caJensenStatement)
    (hAvgBound : caAvgBoundStatement)
    (hEmpirical : caEmpiricalStatement)
    (hFactorLog : caFactorLogStatement)
    (hLogInt : caLogIntStatement)
    (hSampleInt : caSampleIntStatement)
    (hCovariance : caCovarianceStatement)
    (hKernelMeas : caKernelMeasStatement)
    (hMarginal : caMarginalStatement)
    (hMGF : caMGFStatement)
    (hBindBound : caBindBoundStatement)
    (hBindIntegral : caBindIntegralStatement)
    (hRepresentation : caRepresentationStatement)
    (hChooseFactor : caChooseFactorStatement)
    (hFixedPick : caFixedPickStatement)
    (hFixedNeg : caFixedNegStatement)
    (hPushBind : caPushBindStatement)
    (hPairPerm : caPairPermStatement)
    (hProdInt : caProdIntStatement)
    (hPairValues : caPairValuesStatement)
    (hCellCount : caCellCountStatement)
    (hProductAvg : caProductAvgStatement)
    (hAvgIntegral : caAvgIntegralStatement)
    (hMixed : caMixedStatement)
    (hExpandSq : caExpandSqStatement)
    (hSquareArith : caSquareArithStatement)
    (hSquareCombine : caSquareCombineStatement)
    (hLogDist : caLogDistStatement)
    (hYoung : caYoungStatement)
    (hWeighted : caWeightedStatement)
    (hLogRate : caLogRateStatement)
    (hPrefixValue : caPrefixValueStatement)
    (hDecay : caDecayStatement)
    (hComplete : caCompleteStatement)
    (hGramClosed : caGramClosedStatement)
    (hFContinuous : caFContinuousStatement)
    (hActContinuous : caActContinuousStatement)
    (hRowBound : caRowBoundStatement)
    (hLogBox : caLogBoxStatement)
    (hDomInt : caDomIntStatement)
    (hDomCont : caDomContStatement)
    (hInsideEq : caInsideEqStatement)
    (hExtend : caExtendStatement)
    (hWeakTest : caWeakTestStatement)
    (hUniformContinuousLimit : caUniformContinuousLimitStatement)
    (hRatioMean : caRatioMeanStatement)
    (hMeanUpper : caMeanUpperStatement)
    (hLogTangent : caLogTangentStatement)
    (hSingleFlip : caSingleFlipStatement)
    (hFlip : caFlipStatement)
    (hReflectIntegral : caReflectIntegralStatement)
    (hShapeLimit : caShapeLimitStatement)
    (hTwoTerms : caTwoTermsStatement)
    (hScalarDeriv : caScalarDerivStatement)
    (hScalarBounds : caScalarBoundsStatement)
    (hDMeas : caDMeasStatement)
    (hUnder : caUnderStatement)
    (hDerivativeLip : caDerivativeLipStatement)
    (hQuadUpper : caQuadUpperStatement)
    (hForward : caForwardStatement)
    (hSlopeCompare : caSlopeCompareStatement)
    (hDCauchy : caDCauchyStatement)
    (hDUniform : caDUniformStatement)
    (hIdentify : caIdentifyStatement)
    (hDClosed : caDClosedStatement)
    : CavityApproximationPackageStatement := by
  intro normal gaussian _ _
  have mom := caMoments_of_bounds hRatio hCoordinate hReciprocal hJensen hAvgBound hEmpirical
  have samp := caSample_of_moments mom hFactorLog hLogInt hSampleInt
  have ker := caKernelFacts_of_covariance hCovariance hKernelMeas
  have mgf := caExp_of_marginal hCovariance ker hMarginal hMGF hBindBound
  have vals := caValues_of_representation ker mgf samp hBindIntegral hRepresentation
  have realize := caRealize_of_normal normal
  have fac := caFactors_of_normal normal hCovariance hChooseFactor
  have sel := caSelection_of_rows ker realize fac hFixedPick hPushBind
  have neg := caNegation_of_rows ker realize fac hFixedNeg hPushBind
  have pref := caPrefix_of_selection sel
  have pairs := caPairs_of_selection sel hPairPerm
  have square := caSquare_of_table mom mgf pairs hProdInt hPairValues hCellCount hProductAvg
    hAvgIntegral hMixed hExpandSq hSquareArith hSquareCombine
  have pair := caPairRate_of_square ker mom mgf vals pref square hLogInt hYoung hLogDist
    hWeighted hLogRate hPrefixValue caScale_of_definition
  have rate := caRate_of_pair hDecay hComplete pair
  have dom := caDomination_of_rows gaussian hRatio hFactorLog hRowBound hLogBox hDomInt
  have inn := caInside_of_common fac hFContinuous hActContinuous dom hDomCont realize ker hInsideEq
  have fc := caFiniteContinuous_of_extension hGramClosed inn hExtend hWeakTest
  have cont := caContinuous_of_rate rate hDecay fc hUniformContinuousLimit
  have fs := caFiniteShape_of_reflection ker mgf mom vals neg hAvgIntegral hRatioMean hMeanUpper
    hLogInt hLogTangent hSingleFlip hReciprocal hFactorLog hFlip hReflectIntegral
  have shape := caShape_of_finite rate fs hShapeLimit
  have path := caPath_of_scalar hTwoTerms hScalarDeriv hScalarBounds
  have integrated := caIntegrated_of_path path hDMeas hUnder
  have fin := caFiniteSmooth_of_integrated ker vals integrated hDerivativeLip
  have dp := caDerivativePairs_of_forward fin pair hQuadUpper hForward hSlopeCompare
  have smooth := caSmooth_of_derivativePairs fin rate hDecay dp hDCauchy hDUniform hIdentify hDClosed
  exact caApproximation_of_parts rate cont shape smooth

end Parisi

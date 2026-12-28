module
public import Parisi.Packages.Interface
public import Parisi.Regression.Assembly.Residual
public import Parisi.Regression.Assembly.Sampling
public import Parisi.Regression.Assembly.Transfer
public import Parisi.Regression.Assembly.Fluctuation
public import Parisi.Regression.Assembly.Moments
public import Parisi.Regression.Assembly.Approximation
public import Parisi.Regression.Assembly.Comparison
public import Parisi.Regression.Assembly.Tests
public import Parisi.Regression.Assembly.Branch
public import Parisi.Regression.Assembly.Bounds

public section
namespace Parisi

theorem RegressionPackage_of_leaves
    (hRows : RegRowsStatement)
    (hScalarVariance : RegScalarVarianceStatement)
    (hSlope : RegSlopeStatement)
    (hCovariance : RegCovarianceStatement)
    (hDecompose : RegDecomposeStatement)
    (hBilinear : RegBilinearStatement)
    (hProductSplit : RegProductSplitStatement)
    (hTagged : RegTaggedStatement)
    (hIntegration : RegIntegrationStatement)
    (hBoltzmann : RegBoltzmannStatement)
    (hKernelMaps : RegKernelMapsStatement)
    (hIndependent : RegIndependentStatement)
    (hHamiltonian : RegHamiltonianStatement)
    (hEnvironment : RegEnvironmentStatement)
    (hOriginalImage : RegOriginalImageStatement)
    (hFreshImage : RegFreshImageStatement)
    (hOldFubini : RegOldFubiniStatement)
    (hChangeImage : RegChangeImageStatement)
    (hNewFubini : RegNewFubiniStatement)
    (hOne : RegOneStatement)
    (hGaugeImage : RegGaugeImageStatement)
    (hLinearLip : RegLinearLipStatement)
    (hCentralSquare : RegCentralSquareStatement)
    (hPullSquare : RegPullSquareStatement)
    (hRealMGF : RegRealMGFStatement)
    (hPairMGF : RegPairMGFStatement)
    (hTiltRatio : RegTiltRatioStatement)
    (hInverse : RegInverseStatement)
    (hTiltMajorant : RegTiltMajorantStatement)
    (hDoubleAverage : RegDoubleAverageStatement)
    (hExpMeasurable : RegExpMeasurableStatement)
    (hNestedExp : RegNestedExpStatement)
    (hResidualJensen : RegResidualJensenStatement)
    (hTails : RegTailsStatement)
    (hFactorBounds : RegFactorBoundsStatement)
    (hExponentMaps : RegExponentMapsStatement)
    (hDifference : RegDifferenceStatement)
    (hSquareArithmetic : RegSquareArithmeticStatement)
    (hSquareIntegral : RegSquareIntegralStatement)
    (hSizeArithmetic : RegSizeArithmeticStatement)
    (hSizeIntegral : RegSizeIntegralStatement)
    (hExpSegment : RegExpSegmentStatement)
    (hCauchy : RegCauchyStatement)
    (hTestAt : RegTestAtStatement)
    (hFieldTest : RegFieldTestStatement)
    (hFieldSplit : RegFieldSplitStatement)
    (hComplexShift : RegComplexShiftStatement)
    (hRange : RegRangeStatement)
    (hRealLaw : RegRealLawStatement)
    (hComplexLaw : RegComplexLawStatement)
    (hFullMean : RegFullMeanStatement)
    (hLambda : RegLambdaStatement)
    (hSign : RegSignStatement)
    (hSpinBound : RegSpinBoundStatement)
    (hWordBound : RegWordBoundStatement)
    (hBoundProduct : RegBoundProductStatement)
    (hMarkMeasurable : RegMarkMeasurableStatement)
    (hMarkAlgebra : RegMarkAlgebraStatement)
    (hMarkInput : RegMarkInputStatement)
    (hResidualWord : RegResidualWordStatement)
    (hConstant : RegConstantStatement)
    (hLinearRewrite : RegLinearRewriteStatement)
    (hWordIntegral : RegWordIntegralStatement)
    (hMeanTransfer : RegMeanTransferStatement)
    (hDivide : RegDivideStatement)
    (hRecenter : RegRecenterStatement)
    (hTriangle : RegTriangleStatement)
    (hTestBound : RegTestBoundStatement)
    (hThin : RegThinStatement)
    (hAverage : RegAverageStatement) : Contracts.RegressionPackageStatement := by
  have hSecondMoments := RegSecondMoments_of_rows hRows hScalarVariance hSlope hCovariance
  have hResidualSum := RegResidualSum_of_scalar hRows hScalarVariance hDecompose
  have hConditional := RegConditional_of_sum hResidualSum hBilinear hProductSplit
  have hSampling := RegSampling_of_tagged hTagged hIntegration
  have hSampleSite := RegSampleSite_of_sampling hSampling hBoltzmann hKernelMaps
  have hTransport := RegTransport_of_images hRows hIndependent hSampleSite hBoltzmann hKernelMaps
    hHamiltonian hEnvironment hTagged hOriginalImage hFreshImage
  have hLift := RegLift_of_transport hTransport hOldFubini hChangeImage hNewFubini
  have hGauge := RegGauge_of_image hSampleSite hOne hBoltzmann hGaugeImage
  have hLinearVariance := RegLinearVariance_of_lip hLinearLip hCentralSquare
  have hFluctuation := RegFluctuation_of_gauge hGauge hLinearVariance hSecondMoments hPullSquare
  have hSectionBound := RegSectionBound_of_inverse hSampleSite hOne hRows hRealMGF hPairMGF
    hTiltRatio hInverse hTiltMajorant hDoubleAverage hExpMeasurable
  have hExpMean := RegExpMean_of_lift hLift hSampleSite hOne hRealMGF hExpMeasurable
    hSectionBound hNestedExp hResidualSum hResidualJensen
  have hMoments := RegMoments_of_exponentials hFluctuation hExpMean hTails
  have hPrefactor := RegPrefactor_of_moments hRows hFactorBounds
  have hDiffL2 := RegDiffL2_of_square hSecondMoments hExponentMaps hDifference hSquareArithmetic
    hSquareIntegral
  have hSizeL2 := RegSizeL2_of_moments hSecondMoments hExponentMaps hPrefactor hSizeArithmetic
    hSizeIntegral
  have hApproximation := RegApproximation_of_squares hSampleSite hRows hFluctuation hMoments
    hPrefactor hDiffL2 hSizeL2 hExponentMaps hExpSegment hCauchy
  have hComparison := RegComparison_of_shift hSampleSite hIndependent hBoltzmann hKernelMaps
    hRows hTestAt hFieldTest hFieldSplit hComplexShift
  have hLawRead := RegLawRead_of_real hSampleSite hRange hRealLaw hComplexLaw
  have hTestFacts := RegTestFacts_of_laws hRange hFullMean hLawRead hLambda hSign hSpinBound
    hWordBound hBoundProduct
  have hEvaluated := RegEvaluated_of_lift hLift hConditional hMarkMeasurable hMarkAlgebra
    hMarkInput hResidualWord
  have hSubstitution := RegSubstitution_of_approximation hEvaluated hSampleSite hApproximation
    hConstant hLinearRewrite hWordIntegral
  have hSiteBounds := RegSiteBounds_of_substitution hTestFacts hSubstitution hComparison
    hSampleSite hMeanTransfer hDivide hRecenter hTriangle
  exact Regression_of_siteBounds hSiteBounds hTestBound hThin hAverage

end Parisi

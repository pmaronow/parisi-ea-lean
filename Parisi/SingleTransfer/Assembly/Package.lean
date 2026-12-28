module
public import Parisi.SingleTransfer.Assembly.Endpoints
public import Parisi.SingleTransfer.Assembly.Symmetry
public import Parisi.SingleTransfer.Assembly.Variance
public import Parisi.SingleTransfer.Assembly.Orbit
public import Parisi.SingleTransfer.Assembly.Interpolation
public import Parisi.SingleTransfer.Assembly.Smoothing
public import Parisi.SingleTransfer.Assembly.Rotation
public import Parisi.SingleTransfer.Assembly.Comparison
public import Parisi.Packages.Interface

public section
open Filter
namespace Parisi
open Parisi.ST Contracts

theorem SingleTransferPackage_of_fixed (fixed : StFixedStatement) :
    SingleTransferPackageStatement := by
  intro path kernel bl gaussian gauge geometry _ p
  have hc : 0 < cost p := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  refine ⟨cost p, hc, (path p).mono ?_⟩
  intro d hd L
  exact fixed bl gaussian gauge geometry p d L (kernel p d L) (hd L)

theorem SingleTransferPackage_of_leaves
    (hStWeight : StWeightStatement)
    (hStBoundedPath : StBoundedPathStatement)
    (hStAtom : StAtomStatement)
    (hStAtomMeas : StAtomMeasStatement)
    (hStFirstLaw : StFirstLawStatement)
    (hStFirstData : StFirstDataStatement)
    (hStLeafSpin : StLeafSpinStatement)
    (hStAvgNoise : StAvgNoiseStatement)
    (hStShiftIndex : StShiftIndexStatement)
    (hStFree : StFreeStatement)
    (hStSignedLaw : StSignedLawStatement)
    (hStJointSigned : StJointSignedStatement)
    (hStGaugeAction : StGaugeActionStatement)
    (hStTranslateAction : StTranslateActionStatement)
    (hStBackward : StBackwardStatement)
    (hStPathLog : StPathLogStatement)
    (hStMoveMean : StMoveMeanStatement)
    (hStIidDensity : StIidDensityStatement)
    (hStLine : StLineStatement)
    (hStMass : StMassStatement)
    (hStDensity : StDensityStatement)
    (hStTransferPlus : StTransferPlusStatement)
    (hStCenter : StCenterStatement)
    (hStFieldGauge : StFieldGaugeStatement)
    (hStFieldLip : StFieldLipStatement)
    (hStBoundMean : StBoundMeanStatement)
    (hStEnergyInt : StEnergyIntStatement)
    (hStRegularData : StRegularDataStatement)
    (hStGaugeBasic : StGaugeBasicStatement)
    (hStGaugeGrad : StGaugeGradStatement)
    (hStMeanGrad : StMeanGradStatement)
    (hStGaugeIntegral : StGaugeIntegralStatement)
    (hStGaugeMean : StGaugeMeanStatement)
    (hStTotalBasic : StTotalBasicStatement)
    (hStTotalIntegral : StTotalIntegralStatement)
    (hStTotalMean : StTotalMeanStatement)
    (hStHitCount : StHitCountStatement)
    (hStZeroColumn : StZeroColumnStatement)
    (hStShiftGrad : StShiftGradStatement)
    (hStSparseSum : StSparseSumStatement)
    (hStNoiseLift : StNoiseLiftStatement)
    (hStIpReference : StIpReferenceStatement)
    (hStIpEnvelope : StIpEnvelopeStatement)
    (hStIpNormalize : StIpNormalizeStatement)
    (hStIpDifferentiate : StIpDifferentiateStatement)
    (hStIpQuotient : StIpQuotientStatement)
    (hStIpRead : StIpReadStatement)
    (hStIpBaseKernel : StIpBaseKernelStatement)
    (hStIpThermalMeas : StIpThermalMeasStatement)
    (hStIpRealization : StIpRealizationStatement)
    (hStIpBound : StIpBoundStatement)
    (hStIpCap : StIpCapStatement)
    (hStIpCapLimit : StIpCapLimitStatement)
    (hStIpFatou : StIpFatouStatement)
    (hStIpThermalCS : StIpThermalCSStatement)
    (hStIpAnnealedCS : StIpAnnealedCSStatement)
    (hStIpProduct : StIpProductStatement)
    (hStIpFTC : StIpFTCStatement)
    (hStSmDual : StSmDualStatement)
    (hStSmInsert : StSmInsertStatement)
    (hStSmKernel : StSmKernelStatement)
    (hStSmDom : StSmDomStatement)
    (hStSmUnder : StSmUnderStatement)
    (hStSmBootstrap : StSmBootstrapStatement)
    (hStSmExponents : StSmExponentsStatement)
    (hStSmChar : StSmCharStatement)
    (hStSmShiftLaw : StSmShiftLawStatement)
    (hStSmTranslate : StSmTranslateStatement)
    (hStSmTilt : StSmTiltStatement)
    (hStSmTransport : StSmTransportStatement)
    (hStSmAngle : StSmAngleStatement)
    (hStSmSlice : StSmSliceStatement)
    (hStSmSupport : StSmSupportStatement)
    (hStSmMoment : StSmMomentStatement)
    (hStSmCauchy : StSmCauchyStatement)
    (hStSmMax : StSmMaxStatement)
    (hStSmMajorant : StSmMajorantStatement)
    (hStSmDirection : StSmDirectionStatement)
    (hStSmEnergy : StSmEnergyStatement)
    (hStSmAverage : StSmAverageStatement)
    (hStSmRoot : StSmRootStatement)
    (hStRoPack : StRoPackStatement)
    (hStRoOrth : StRoOrthStatement)
    (hStRoGram : StRoGramStatement)
    (hStRoAction : StRoActionStatement)
    (hStRoMove : StRoMoveStatement)
    (hStRoNorm : StRoNormStatement)
    (hStRoEnergy : StRoEnergyStatement)
    (hStRoQuotient : StRoQuotientStatement)
    (hStRoBound : StRoBoundStatement)
    (hStRoSquare : StRoSquareStatement)
    (hStRoTrig : StRoTrigStatement)
    (hStRoMajorant : StRoMajorantStatement)
    (hStRoMeas : StRoMeasStatement)
    (hStRoMoment : StRoMomentStatement)
    (hStRoIntegrate : StRoIntegrateStatement)
    (hStRoDisc : StRoDiscStatement)
    (hStRoSmooth : StRoSmoothStatement)
    (hStRoFubini : StRoFubiniStatement)
    (hStRoFlip : StRoFlipStatement)
    (hStRoZero : StRoZeroStatement)
    (hStRoTree : StRoTreeStatement)
    (hStCancel : StCancelStatement)
    (hStChoice : StChoiceStatement)
    (hStTriangle : StTriangleStatement)
    (hStClip : StClipStatement)
    (hStMaxIntegrable : StMaxIntegrableStatement)
    (hStClipLimit : StClipLimitStatement)
    : SingleTransferPackageStatement := by
  have meas := StWeightMeas_of_atoms hStAtom hStAtomMeas
  have evalF := StSampleEval_of_atoms hStAtom hStFirstLaw
  have identify := StIdentify_of_path hStBoundedPath hStLeafSpin
  have marginal := StMarginal_of_identification hStWeight hStAvgNoise
  have symm := StPathSym_of_backward hStSignedLaw hStJointSigned hStBackward hStPathLog
  have stable := StStable_of_pathSym hStShiftIndex hStGaugeAction hStTranslateAction symm hStMoveMean
  have atPlus := StAtPlus_of_density hStGaugeAction symm hStMass hStIidDensity hStDensity
    hStLine hStTransferPlus
  have scoreB := StScore_of_lip hStFieldGauge hStFieldLip hStCenter
  have energy := StEnergy_of_integral hStBoundMean hStEnergyInt hStCenter
  have gauge := StGaugeStep_of_mean hStRegularData hStGaugeBasic hStGaugeGrad hStMeanGrad
    hStGaugeIntegral hStGaugeMean
  have grad : StSumGradStatement :=
    StSumGrad_of_sparse hStShiftIndex hStHitCount hStZeroColumn hStShiftGrad hStSparseSum
  have orbit := StOrbit_of_steps hStShiftIndex hStFree hStTranslateAction hStSignedLaw
    hStRegularData gauge hStTotalBasic hStTotalIntegral hStTotalMean grad hStNoiseLift
  have interp := StInterpolation_of_leaves hStIpReference hStIpEnvelope hStIpNormalize
    hStIpDifferentiate hStIpQuotient hStIpRead hStIpBaseKernel hStIpThermalMeas hStIpRealization
    hStIpBound hStIpCap hStIpCapLimit hStIpFatou hStIpThermalCS hStIpAnnealedCS hStIpProduct
    hStIpFTC
  have law := StRotationLaw_of_leaves hStRoPack hStRoOrth hStRoGram hStRoAction
  have smoothing := StSmoothing_of_leaves law hStSmDual hStSmInsert hStSmKernel hStSmDom
    hStSmUnder hStSmBootstrap hStSmExponents hStSmChar hStSmShiftLaw hStSmTranslate hStSmTilt
    hStSmTransport hStSmAngle hStSmSlice hStSmSupport hStSmMoment hStSmCauchy hStSmMax
    hStSmMajorant hStSmDirection hStSmEnergy hStSmAverage hStSmRoot
  have rotation := StRotation_of_leaves hStWeight law hStSmMoment hStSmMax hStRoMove hStRoNorm
    hStRoEnergy hStRoQuotient hStRoBound hStRoSquare hStRoTrig hStRoMajorant hStRoMeas
    hStRoMoment hStRoIntegrate hStRoDisc hStRoSmooth hStRoFubini hStRoFlip hStRoZero hStRoTree
  have sm := StSmooth_of_spreads identify marginal stable hStRegularData orbit atPlus
    energy scoreB hStBoundedPath interp hStCancel
  have bd := StBounded_of_rotation hStChoice smoothing meas rotation hStTriangle
  have uc := StUnclip_of_tendsto hStWeight meas hStChoice hStClip hStMaxIntegrable hStClipLimit
  exact SingleTransferPackage_of_fixed (StFixed_of_measurable sm bd uc hStFirstData evalF)

end Parisi

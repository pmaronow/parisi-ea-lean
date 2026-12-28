module
public import Parisi.Core.Interface
public import Parisi.Cascade.Interface
public import Parisi.Local.Interface
public import Parisi.Spatial.Interface
public import Parisi.Main.Interface

@[expose] public section
namespace Parisi.Contracts

def GeometryPackageStatement : Prop :=
  GeometryStatement

def SpinKernelPackageStatement : Prop :=
  SpinKernelStatement

def ReplicasPackageStatement : Prop :=
  ReplicasStatement

def WeakLawsPackageStatement : Prop :=
  WeakLawsStatement

def GaussianPackageStatement : Prop :=
  GaussianStatement

def ScalesPackageStatement : Prop :=
  GeometryStatement → ScalesStatement

def CorrelationAlgebraPackageStatement : Prop :=
  ReplicasStatement → CorrelationAlgebraStatement

def PoissonArrivalPackageStatement : Prop :=
  ReplicasStatement → PoissonArrivalStatement

def PeriodicCompactnessPackageStatement : Prop :=
  GeometryStatement → SpinKernelStatement → WeakLawsStatement → PeriodicCompactnessStatement

def GibbsSpecificationPackageStatement : Prop :=
  GeometryStatement → SpinKernelStatement → WeakLawsStatement → ReplicasStatement → GibbsSpecificationStatement

def PeriodicApproximationPackageStatement : Prop :=
  GeometryStatement → SpinKernelStatement → WeakLawsStatement → ReplicasStatement → PeriodicApproximationStatement

def QuenchedPackageStatement : Prop :=
  ReplicasStatement → WeakLawsStatement → QuenchedStatement

def FourReplicasPackageStatement : Prop :=
  WeakLawsStatement → FourReplicasStatement

def VarianceSplitPackageStatement : Prop :=
  ReplicasStatement → WeakLawsStatement → VarianceSplitStatement

def SupportPackageStatement : Prop :=
  WeakLawsStatement → ReplicasStatement → SupportStatement

def BandsPackageStatement : Prop :=
  WeakLawsStatement → ReplicasStatement → BandsStatement

def DiracTestsPackageStatement : Prop :=
  WeakLawsStatement → ReplicasStatement → DiracTestsStatement

def AtomicApproximationPackageStatement : Prop :=
  WeakLawsStatement → AtomicApproximationStatement

def GramDuplicationPackageStatement : Prop :=
  WeakLawsStatement → GramDuplicationStatement

def HilbertRepresentationPackageStatement : Prop :=
  WeakLawsStatement → ReplicasStatement → HilbertRepresentationStatement

def TorusProfilePackageStatement : Prop :=
  GeometryStatement → SpinKernelStatement → ReplicasStatement → GaussianStatement → TorusProfileStatement

def ScalarSmoothingPackageStatement : Prop :=
  GaussianStatement → ScalarSmoothingStatement

def NormalRealizationPackageStatement : Prop :=
  GaussianStatement → NormalRealizationStatement

def AtFixedPointPackageStatement : Prop :=
  GaussianStatement → AtFixedPointStatement

def HeatPackageStatement : Prop :=
  GaussianStatement → HeatStatement

def ChainingPackageStatement : Prop :=
  GaussianStatement → ChainingStatement

def BrascampPackageStatement : Prop :=
  GaussianStatement → BrascampStatement

def GaugePackageStatement : Prop :=
  SpinKernelStatement → ReplicasStatement → GaussianStatement → GaugeStatement

def ShiftedFieldsPackageStatement : Prop :=
  GaussianStatement → ShiftedFieldsStatement

def UniformLimitsPackageStatement : Prop :=
  ScalesStatement → UniformLimitsStatement

def LengthPackageStatement : Prop :=
  ScalesStatement → GeometryStatement → LengthStatement

def TorusSpectrumPackageStatement : Prop :=
  GeometryStatement → ScalesStatement → TorusSpectrumStatement

def ScheduleBoundsPackageStatement : Prop :=
  ScalesStatement → ScheduleBoundsStatement

def SusceptibilityPackageStatement : Prop :=
  GeometryStatement → ScalesStatement → CorrelationAlgebraStatement → SusceptibilityStatement

def PoissonWeightsPackageStatement : Prop :=
  PoissonArrivalStatement → ReplicasStatement → PoissonWeightsStatement

def GramUniquenessPackageStatement : Prop :=
  GramDuplicationStatement → WeakLawsStatement → GramUniquenessStatement

def WindowWeightsPackageStatement : Prop :=
  GeometryStatement → TorusProfileStatement → ReplicasStatement → WindowWeightsStatement

def GlobalJensenPackageStatement : Prop :=
  TorusProfileStatement → ReplicasStatement → GlobalJensenStatement

def CavityApproximationPackageStatement : Prop :=
  NormalRealizationStatement → GaussianStatement → WeakLawsStatement → ReplicasStatement → CavityApproximationStatement

def WeightedInterpolationPackageStatement : Prop :=
  NormalRealizationStatement → GaussianStatement → WeightedInterpolationStatement

def ConcentrationPackageStatement : Prop :=
  GaussianStatement → BrascampStatement → ConcentrationStatement

def ConcavityPackageStatement : Prop :=
  HeatStatement → GaugeStatement → BrascampStatement → SpinKernelStatement → ConcavityStatement

def WindowTransferPackageStatement : Prop :=
  WeakLawsStatement → ReplicasStatement → UniformLimitsStatement → WindowTransferStatement

def CascadeMarkingPackageStatement : Prop :=
  PoissonWeightsStatement → ReplicasStatement → CascadeMarkingStatement

def CascadeSamplesPackageStatement : Prop :=
  PoissonWeightsStatement → AtomicApproximationStatement → ReplicasStatement → CascadeSamplesStatement

def AuxKernelPackageStatement : Prop :=
  PoissonWeightsStatement → GaussianStatement → SpinKernelStatement → ReplicasStatement → TorusProfileStatement → GeometryStatement → AuxKernelStatement

def WindowCouplingPackageStatement : Prop :=
  WindowWeightsStatement → ScalesStatement → GeometryStatement → ReplicasStatement → WindowCouplingStatement

def CavityEvaluationPackageStatement : Prop :=
  CavityApproximationStatement → GaussianStatement → ReplicasStatement → CavityEvaluationStatement

def MaximaPackageStatement : Prop :=
  ChainingStatement → ConcentrationStatement → GaussianStatement → BrascampStatement → MaximaStatement

def CascadeClassificationPackageStatement : Prop :=
  GramUniquenessStatement → GramDuplicationStatement → CascadeSamplesStatement → AtomicApproximationStatement → WeakLawsStatement → CascadeClassificationStatement

def SpectralMomentsPackageStatement : Prop :=
  TorusSpectrumStatement → AuxKernelStatement → ReplicasStatement → GeometryStatement → SpectralMomentsStatement

def AuxPathPackageStatement : Prop :=
  AuxKernelStatement → CascadeMarkingStatement → GaussianStatement → GaugeStatement → BrascampStatement → TorusSpectrumStatement → ReplicasStatement → GeometryStatement → AuxPathStatement

def PinRemovalPackageStatement : Prop :=
  AuxKernelStatement → HeatStatement → GaussianStatement → SpinKernelStatement → ReplicasStatement → PinRemovalStatement

def PinLikelihoodPackageStatement : Prop :=
  AuxKernelStatement → GaussianStatement → SpinKernelStatement → TorusProfileStatement → PinLikelihoodStatement

def ExchangeScorePackageStatement : Prop :=
  AuxKernelStatement → HeatStatement → SpinKernelStatement → ReplicasStatement → TorusProfileStatement → ExchangeScoreStatement

def ProfilePackageStatement : Prop :=
  SpinKernelStatement → ReplicasStatement → GaussianStatement → NormalRealizationStatement → CavityEvaluationStatement → ProfileStatement

def FactorPackageStatement : Prop :=
  GaussianStatement → GaugeStatement → MaximaStatement → ReplicasStatement → FactorStatement

def DirectingPackageStatement : Prop :=
  HilbertRepresentationStatement → CascadeClassificationStatement → ReplicasStatement → WeakLawsStatement → DirectingStatement

def FiniteRecursionPackageStatement : Prop :=
  CavityEvaluationStatement → NormalRealizationStatement → ScalarSmoothingStatement → CascadeClassificationStatement → CascadeMarkingStatement → CascadeSamplesStatement → AtomicApproximationStatement → GaussianStatement → WeakLawsStatement → ReplicasStatement → FiniteRecursionStatement

def LocalChainPackageStatement : Prop :=
  TorusSpectrumStatement → SpectralMomentsStatement → AuxKernelStatement → GeometryStatement → ReplicasStatement → TorusProfileStatement → LocalChainStatement

def AuxLevelPackageStatement : Prop :=
  AuxPathStatement → GaussianStatement → TorusSpectrumStatement → AuxKernelStatement → ScalesStatement → GeometryStatement → AuxLevelStatement

def SingleTransferPackageStatement : Prop :=
  AuxPathStatement → AuxKernelStatement → BrascampStatement → GaussianStatement → GaugeStatement → GeometryStatement → TorusProfileStatement → SingleTransferStatement

def PinSeriesPackageStatement : Prop :=
  ExchangeScoreStatement → AuxKernelStatement → HeatStatement → GaussianStatement → SpinKernelStatement → ReplicasStatement → ScalesStatement → TorusProfileStatement → PinSeriesStatement

def RetentionIdentityPackageStatement : Prop :=
  GaussianStatement → SpinKernelStatement → ProfileStatement → ConcavityStatement → RetentionIdentityStatement

def SensitivityPackageStatement : Prop :=
  GaussianStatement → SpinKernelStatement → ReplicasStatement → GaugeStatement → BrascampStatement → ProfileStatement → SensitivityStatement

def BranchPackageStatement : Prop :=
  FactorStatement → SpinKernelStatement → ReplicasStatement → GaussianStatement → ProfileStatement → GaugeStatement → BranchStatement

def ParisiConvexityPackageStatement : Prop :=
  FiniteRecursionStatement → AtomicApproximationStatement → GaussianStatement → ScalarSmoothingStatement → ParisiConvexityStatement

def GuerraFinitePackageStatement : Prop :=
  WeightedInterpolationStatement → NormalRealizationStatement → FiniteRecursionStatement → CascadeMarkingStatement → PoissonWeightsStatement → AtomicApproximationStatement → GaussianStatement → ScalarSmoothingStatement → GuerraFiniteStatement

def PinCoefficientsPackageStatement : Prop :=
  SingleTransferStatement → PinLikelihoodStatement → PinRemovalStatement → GaussianStatement → ScalesStatement → GeometryStatement → PinCoefficientsStatement

def ColumnSwapPackageStatement : Prop :=
  LocalChainStatement → PinSeriesStatement → AuxKernelStatement → TorusSpectrumStatement → ScalesStatement → GeometryStatement → ColumnSwapStatement

def RegressionPackageStatement : Prop :=
  BranchStatement → ShiftedFieldsStatement → GaugeStatement → BrascampStatement → GaussianStatement → ProfileStatement → ReplicasStatement → RegressionStatement

def ParisiMinimumPackageStatement : Prop :=
  ParisiConvexityStatement → FiniteRecursionStatement → WeakLawsStatement → ParisiMinimumStatement

def GuerraPackageStatement : Prop :=
  GuerraFiniteStatement → FiniteRecursionStatement → AtomicApproximationStatement → GaussianStatement → SpinKernelStatement → GuerraStatement

def PinProductsPackageStatement : Prop :=
  PinCoefficientsStatement → PinLikelihoodStatement → PinRemovalStatement → GaussianStatement → ReplicasStatement → ScalesStatement → PinProductsStatement

def SwapRemainderPackageStatement : Prop :=
  ColumnSwapStatement → LocalChainStatement → PinSeriesStatement → ExchangeScoreStatement → AuxKernelStatement → ReplicasStatement → SwapRemainderStatement

def TypicalPackageStatement : Prop :=
  RegressionStatement → ProfileStatement → WeakLawsStatement → CascadeClassificationStatement → TypicalStatement

def AtVariationPackageStatement : Prop :=
  AtFixedPointStatement → FiniteRecursionStatement → ParisiMinimumStatement → GaussianStatement → AtVariationStatement

def AtCurvaturePackageStatement : Prop :=
  AtFixedPointStatement → FiniteRecursionStatement → ParisiMinimumStatement → GaussianStatement → AtCurvatureStatement

def PermutationsPackageStatement : Prop :=
  ProfileStatement → ConcavityStatement → GuerraStatement → ParisiMinimumStatement → PermutationsStatement

def StarGeometryPackageStatement : Prop :=
  PinProductsStatement → GeometryStatement → ReplicasStatement → ScalesStatement → StarGeometryStatement

def TaylorExpansionPackageStatement : Prop :=
  SwapRemainderStatement → ExchangeScoreStatement → PinSeriesStatement → LocalChainStatement → AuxKernelStatement → TorusSpectrumStatement → ScalesStatement → GeometryStatement → TaylorExpansionStatement

def AtCriterionPackageStatement : Prop :=
  AtVariationStatement → AtCurvatureStatement → AtCriterionStatement

def LowerPackageStatement : Prop :=
  ProfileStatement → PermutationsStatement → TypicalStatement → CavityEvaluationStatement → FiniteRecursionStatement → ParisiMinimumStatement → CascadeClassificationStatement → WeakLawsStatement → LowerStatement

def OddExpansionPackageStatement : Prop :=
  TaylorExpansionStatement → ColumnSwapStatement → LocalChainStatement → TorusSpectrumStatement → AuxKernelStatement → ScalesStatement → OddExpansionStatement

def RetentionPackageStatement : Prop :=
  RetentionIdentityStatement → LowerStatement → PermutationsStatement → RetentionStatement

def StabilityPackageStatement : Prop :=
  SensitivityStatement → ProfileStatement → CavityEvaluationStatement → FiniteRecursionStatement → TypicalStatement → LowerStatement → CascadeClassificationStatement → WeakLawsStatement → StabilityStatement

def OddIterationPackageStatement : Prop :=
  OddExpansionStatement → LocalChainStatement → PinSeriesStatement → AuxKernelStatement → ScalesStatement → OddIterationStatement

def NearFullPackageStatement : Prop :=
  RetentionIdentityStatement → RetentionStatement → ProfileStatement → SpinKernelStatement → NearFullStatement

def MomentBoundPackageStatement : Prop :=
  OddIterationStatement → LocalChainStatement → AuxLevelStatement → StarGeometryStatement → PinSeriesStatement → AuxKernelStatement → ScalesStatement → GeometryStatement → MomentBoundStatement

def ProfileLimitPackageStatement : Prop :=
  TorusProfileStatement → GeometryStatement → ReplicasStatement → WeakLawsStatement → UniformLimitsStatement → ProfileStatement → TypicalStatement → LowerStatement → PermutationsStatement → StabilityStatement → NearFullStatement → ParisiMinimumStatement → ProfileLimitStatement

def SiteSwapPackageStatement : Prop :=
  ExchangeScoreStatement → MomentBoundStatement → AuxKernelStatement → GeometryStatement → ReplicasStatement → ScalesStatement → TorusProfileStatement → SiteSwapStatement

def PinnedPairingPackageStatement : Prop :=
  MomentBoundStatement → OddIterationStatement → LocalChainStatement → PinSeriesStatement → AuxKernelStatement → TorusSpectrumStatement → ScalesStatement → GeometryStatement → PinnedPairingStatement

def NeighborPairPackageStatement : Prop :=
  SiteSwapStatement → GeometryStatement → TorusProfileStatement → ReplicasStatement → NeighborPairStatement

def ComparisonRecursionPackageStatement : Prop :=
  PinnedPairingStatement → OddIterationStatement → MomentBoundStatement → LocalChainStatement → ExchangeScoreStatement → PinSeriesStatement → AuxKernelStatement → GeometryStatement → ScalesStatement → ComparisonRecursionStatement

def GrowingComparisonPackageStatement : Prop :=
  ComparisonRecursionStatement → ScheduleBoundsStatement → StarGeometryStatement → PinSeriesStatement → AuxLevelStatement → PinnedPairingStatement → SpectralMomentsStatement → TorusSpectrumStatement → LocalChainStatement → AuxKernelStatement → ScalesStatement → GeometryStatement → GrowingComparisonStatement

def CoherencePackageStatement : Prop :=
  GrowingComparisonStatement → SpectralMomentsStatement → AuxKernelStatement → TorusProfileStatement → ReplicasStatement → GeometryStatement → ScalesStatement → CoherenceStatement

def MixedPairsPackageStatement : Prop :=
  NeighborPairStatement → CoherenceStatement → ScalesStatement → TorusProfileStatement → ReplicasStatement → MixedPairsStatement

structure Inputs : Prop where
  fromGeometry : GeometryPackageStatement
  fromSpinKernel : SpinKernelPackageStatement
  fromReplicas : ReplicasPackageStatement
  fromWeakLaws : WeakLawsPackageStatement
  fromGaussian : GaussianPackageStatement
  fromScales : ScalesPackageStatement
  fromCorrelationAlgebra : CorrelationAlgebraPackageStatement
  fromPoissonArrival : PoissonArrivalPackageStatement
  fromPeriodicCompactness : PeriodicCompactnessPackageStatement
  fromGibbsSpecification : GibbsSpecificationPackageStatement
  fromPeriodicApproximation : PeriodicApproximationPackageStatement
  fromQuenched : QuenchedPackageStatement
  fromFourReplicas : FourReplicasPackageStatement
  fromVarianceSplit : VarianceSplitPackageStatement
  fromSupport : SupportPackageStatement
  fromBands : BandsPackageStatement
  fromDiracTests : DiracTestsPackageStatement
  fromAtomicApproximation : AtomicApproximationPackageStatement
  fromGramDuplication : GramDuplicationPackageStatement
  fromHilbertRepresentation : HilbertRepresentationPackageStatement
  fromTorusProfile : TorusProfilePackageStatement
  fromScalarSmoothing : ScalarSmoothingPackageStatement
  fromNormalRealization : NormalRealizationPackageStatement
  fromAtFixedPoint : AtFixedPointPackageStatement
  fromHeat : HeatPackageStatement
  fromChaining : ChainingPackageStatement
  fromBrascamp : BrascampPackageStatement
  fromGauge : GaugePackageStatement
  fromShiftedFields : ShiftedFieldsPackageStatement
  fromUniformLimits : UniformLimitsPackageStatement
  fromLength : LengthPackageStatement
  fromTorusSpectrum : TorusSpectrumPackageStatement
  fromScheduleBounds : ScheduleBoundsPackageStatement
  fromSusceptibility : SusceptibilityPackageStatement
  fromPoissonWeights : PoissonWeightsPackageStatement
  fromGramUniqueness : GramUniquenessPackageStatement
  fromWindowWeights : WindowWeightsPackageStatement
  fromGlobalJensen : GlobalJensenPackageStatement
  fromCavityApproximation : CavityApproximationPackageStatement
  fromWeightedInterpolation : WeightedInterpolationPackageStatement
  fromConcentration : ConcentrationPackageStatement
  fromConcavity : ConcavityPackageStatement
  fromWindowTransfer : WindowTransferPackageStatement
  fromCascadeMarking : CascadeMarkingPackageStatement
  fromCascadeSamples : CascadeSamplesPackageStatement
  fromAuxKernel : AuxKernelPackageStatement
  fromWindowCoupling : WindowCouplingPackageStatement
  fromCavityEvaluation : CavityEvaluationPackageStatement
  fromMaxima : MaximaPackageStatement
  fromCascadeClassification : CascadeClassificationPackageStatement
  fromSpectralMoments : SpectralMomentsPackageStatement
  fromAuxPath : AuxPathPackageStatement
  fromPinRemoval : PinRemovalPackageStatement
  fromPinLikelihood : PinLikelihoodPackageStatement
  fromExchangeScore : ExchangeScorePackageStatement
  fromProfile : ProfilePackageStatement
  fromFactor : FactorPackageStatement
  fromDirecting : DirectingPackageStatement
  fromFiniteRecursion : FiniteRecursionPackageStatement
  fromLocalChain : LocalChainPackageStatement
  fromAuxLevel : AuxLevelPackageStatement
  fromSingleTransfer : SingleTransferPackageStatement
  fromPinSeries : PinSeriesPackageStatement
  fromRetentionIdentity : RetentionIdentityPackageStatement
  fromSensitivity : SensitivityPackageStatement
  fromBranch : BranchPackageStatement
  fromParisiConvexity : ParisiConvexityPackageStatement
  fromGuerraFinite : GuerraFinitePackageStatement
  fromPinCoefficients : PinCoefficientsPackageStatement
  fromColumnSwap : ColumnSwapPackageStatement
  fromRegression : RegressionPackageStatement
  fromParisiMinimum : ParisiMinimumPackageStatement
  fromGuerra : GuerraPackageStatement
  fromPinProducts : PinProductsPackageStatement
  fromSwapRemainder : SwapRemainderPackageStatement
  fromTypical : TypicalPackageStatement
  fromAtVariation : AtVariationPackageStatement
  fromAtCurvature : AtCurvaturePackageStatement
  fromPermutations : PermutationsPackageStatement
  fromStarGeometry : StarGeometryPackageStatement
  fromTaylorExpansion : TaylorExpansionPackageStatement
  fromAtCriterion : AtCriterionPackageStatement
  fromLower : LowerPackageStatement
  fromOddExpansion : OddExpansionPackageStatement
  fromRetention : RetentionPackageStatement
  fromStability : StabilityPackageStatement
  fromOddIteration : OddIterationPackageStatement
  fromNearFull : NearFullPackageStatement
  fromMomentBound : MomentBoundPackageStatement
  fromProfileLimit : ProfileLimitPackageStatement
  fromSiteSwap : SiteSwapPackageStatement
  fromPinnedPairing : PinnedPairingPackageStatement
  fromNeighborPair : NeighborPairPackageStatement
  fromComparisonRecursion : ComparisonRecursionPackageStatement
  fromGrowingComparison : GrowingComparisonPackageStatement
  fromCoherence : CoherencePackageStatement
  fromMixedPairs : MixedPairsPackageStatement

structure Outputs : Prop where
  outGeometry : GeometryStatement
  outSpinKernel : SpinKernelStatement
  outReplicas : ReplicasStatement
  outWeakLaws : WeakLawsStatement
  outGaussian : GaussianStatement
  outScales : ScalesStatement
  outCorrelationAlgebra : CorrelationAlgebraStatement
  outPoissonArrival : PoissonArrivalStatement
  outPeriodicCompactness : PeriodicCompactnessStatement
  outGibbsSpecification : GibbsSpecificationStatement
  outPeriodicApproximation : PeriodicApproximationStatement
  outQuenched : QuenchedStatement
  outFourReplicas : FourReplicasStatement
  outVarianceSplit : VarianceSplitStatement
  outSupport : SupportStatement
  outBands : BandsStatement
  outDiracTests : DiracTestsStatement
  outAtomicApproximation : AtomicApproximationStatement
  outGramDuplication : GramDuplicationStatement
  outHilbertRepresentation : HilbertRepresentationStatement
  outTorusProfile : TorusProfileStatement
  outScalarSmoothing : ScalarSmoothingStatement
  outNormalRealization : NormalRealizationStatement
  outAtFixedPoint : AtFixedPointStatement
  outHeat : HeatStatement
  outChaining : ChainingStatement
  outBrascamp : BrascampStatement
  outGauge : GaugeStatement
  outShiftedFields : ShiftedFieldsStatement
  outUniformLimits : UniformLimitsStatement
  outLength : LengthStatement
  outTorusSpectrum : TorusSpectrumStatement
  outScheduleBounds : ScheduleBoundsStatement
  outSusceptibility : SusceptibilityStatement
  outPoissonWeights : PoissonWeightsStatement
  outGramUniqueness : GramUniquenessStatement
  outWindowWeights : WindowWeightsStatement
  outGlobalJensen : GlobalJensenStatement
  outCavityApproximation : CavityApproximationStatement
  outWeightedInterpolation : WeightedInterpolationStatement
  outConcentration : ConcentrationStatement
  outConcavity : ConcavityStatement
  outWindowTransfer : WindowTransferStatement
  outCascadeMarking : CascadeMarkingStatement
  outCascadeSamples : CascadeSamplesStatement
  outAuxKernel : AuxKernelStatement
  outWindowCoupling : WindowCouplingStatement
  outCavityEvaluation : CavityEvaluationStatement
  outMaxima : MaximaStatement
  outCascadeClassification : CascadeClassificationStatement
  outSpectralMoments : SpectralMomentsStatement
  outAuxPath : AuxPathStatement
  outPinRemoval : PinRemovalStatement
  outPinLikelihood : PinLikelihoodStatement
  outExchangeScore : ExchangeScoreStatement
  outProfile : ProfileStatement
  outFactor : FactorStatement
  outDirecting : DirectingStatement
  outFiniteRecursion : FiniteRecursionStatement
  outLocalChain : LocalChainStatement
  outAuxLevel : AuxLevelStatement
  outSingleTransfer : SingleTransferStatement
  outPinSeries : PinSeriesStatement
  outRetentionIdentity : RetentionIdentityStatement
  outSensitivity : SensitivityStatement
  outBranch : BranchStatement
  outParisiConvexity : ParisiConvexityStatement
  outGuerraFinite : GuerraFiniteStatement
  outPinCoefficients : PinCoefficientsStatement
  outColumnSwap : ColumnSwapStatement
  outRegression : RegressionStatement
  outParisiMinimum : ParisiMinimumStatement
  outGuerra : GuerraStatement
  outPinProducts : PinProductsStatement
  outSwapRemainder : SwapRemainderStatement
  outTypical : TypicalStatement
  outAtVariation : AtVariationStatement
  outAtCurvature : AtCurvatureStatement
  outPermutations : PermutationsStatement
  outStarGeometry : StarGeometryStatement
  outTaylorExpansion : TaylorExpansionStatement
  outAtCriterion : AtCriterionStatement
  outLower : LowerStatement
  outOddExpansion : OddExpansionStatement
  outRetention : RetentionStatement
  outStability : StabilityStatement
  outOddIteration : OddIterationStatement
  outNearFull : NearFullStatement
  outMomentBound : MomentBoundStatement
  outProfileLimit : ProfileLimitStatement
  outSiteSwap : SiteSwapStatement
  outPinnedPairing : PinnedPairingStatement
  outNeighborPair : NeighborPairStatement
  outComparisonRecursion : ComparisonRecursionStatement
  outGrowingComparison : GrowingComparisonStatement
  outCoherence : CoherenceStatement
  outMixedPairs : MixedPairsStatement

theorem assemble_of_packages (H : Inputs) : Outputs := by
  have hGeometry : GeometryStatement := H.fromGeometry
  have hSpinKernel : SpinKernelStatement := H.fromSpinKernel
  have hReplicas : ReplicasStatement := H.fromReplicas
  have hWeakLaws : WeakLawsStatement := H.fromWeakLaws
  have hGaussian : GaussianStatement := H.fromGaussian
  have hScales : ScalesStatement := H.fromScales hGeometry
  have hCorrelationAlgebra : CorrelationAlgebraStatement := H.fromCorrelationAlgebra hReplicas
  have hPoissonArrival : PoissonArrivalStatement := H.fromPoissonArrival hReplicas
  have hPeriodicCompactness : PeriodicCompactnessStatement := H.fromPeriodicCompactness hGeometry hSpinKernel hWeakLaws
  have hGibbsSpecification : GibbsSpecificationStatement := H.fromGibbsSpecification hGeometry hSpinKernel hWeakLaws hReplicas
  have hPeriodicApproximation : PeriodicApproximationStatement := H.fromPeriodicApproximation hGeometry hSpinKernel hWeakLaws hReplicas
  have hQuenched : QuenchedStatement := H.fromQuenched hReplicas hWeakLaws
  have hFourReplicas : FourReplicasStatement := H.fromFourReplicas hWeakLaws
  have hVarianceSplit : VarianceSplitStatement := H.fromVarianceSplit hReplicas hWeakLaws
  have hSupport : SupportStatement := H.fromSupport hWeakLaws hReplicas
  have hBands : BandsStatement := H.fromBands hWeakLaws hReplicas
  have hDiracTests : DiracTestsStatement := H.fromDiracTests hWeakLaws hReplicas
  have hAtomicApproximation : AtomicApproximationStatement := H.fromAtomicApproximation hWeakLaws
  have hGramDuplication : GramDuplicationStatement := H.fromGramDuplication hWeakLaws
  have hHilbertRepresentation : HilbertRepresentationStatement := H.fromHilbertRepresentation hWeakLaws hReplicas
  have hTorusProfile : TorusProfileStatement := H.fromTorusProfile hGeometry hSpinKernel hReplicas hGaussian
  have hScalarSmoothing : ScalarSmoothingStatement := H.fromScalarSmoothing hGaussian
  have hNormalRealization : NormalRealizationStatement := H.fromNormalRealization hGaussian
  have hAtFixedPoint : AtFixedPointStatement := H.fromAtFixedPoint hGaussian
  have hHeat : HeatStatement := H.fromHeat hGaussian
  have hChaining : ChainingStatement := H.fromChaining hGaussian
  have hBrascamp : BrascampStatement := H.fromBrascamp hGaussian
  have hGauge : GaugeStatement := H.fromGauge hSpinKernel hReplicas hGaussian
  have hShiftedFields : ShiftedFieldsStatement := H.fromShiftedFields hGaussian
  have hUniformLimits : UniformLimitsStatement := H.fromUniformLimits hScales
  have hLength : LengthStatement := H.fromLength hScales hGeometry
  have hTorusSpectrum : TorusSpectrumStatement := H.fromTorusSpectrum hGeometry hScales
  have hScheduleBounds : ScheduleBoundsStatement := H.fromScheduleBounds hScales
  have hSusceptibility : SusceptibilityStatement := H.fromSusceptibility hGeometry hScales hCorrelationAlgebra
  have hPoissonWeights : PoissonWeightsStatement := H.fromPoissonWeights hPoissonArrival hReplicas
  have hGramUniqueness : GramUniquenessStatement := H.fromGramUniqueness hGramDuplication hWeakLaws
  have hWindowWeights : WindowWeightsStatement := H.fromWindowWeights hGeometry hTorusProfile hReplicas
  have hGlobalJensen : GlobalJensenStatement := H.fromGlobalJensen hTorusProfile hReplicas
  have hCavityApproximation : CavityApproximationStatement := H.fromCavityApproximation hNormalRealization hGaussian hWeakLaws hReplicas
  have hWeightedInterpolation : WeightedInterpolationStatement := H.fromWeightedInterpolation hNormalRealization hGaussian
  have hConcentration : ConcentrationStatement := H.fromConcentration hGaussian hBrascamp
  have hConcavity : ConcavityStatement := H.fromConcavity hHeat hGauge hBrascamp hSpinKernel
  have hWindowTransfer : WindowTransferStatement := H.fromWindowTransfer hWeakLaws hReplicas hUniformLimits
  have hCascadeMarking : CascadeMarkingStatement := H.fromCascadeMarking hPoissonWeights hReplicas
  have hCascadeSamples : CascadeSamplesStatement := H.fromCascadeSamples hPoissonWeights hAtomicApproximation hReplicas
  have hAuxKernel : AuxKernelStatement := H.fromAuxKernel hPoissonWeights hGaussian hSpinKernel hReplicas hTorusProfile hGeometry
  have hWindowCoupling : WindowCouplingStatement := H.fromWindowCoupling hWindowWeights hScales hGeometry hReplicas
  have hCavityEvaluation : CavityEvaluationStatement := H.fromCavityEvaluation hCavityApproximation hGaussian hReplicas
  have hMaxima : MaximaStatement := H.fromMaxima hChaining hConcentration hGaussian hBrascamp
  have hCascadeClassification : CascadeClassificationStatement := H.fromCascadeClassification hGramUniqueness hGramDuplication hCascadeSamples hAtomicApproximation hWeakLaws
  have hSpectralMoments : SpectralMomentsStatement := H.fromSpectralMoments hTorusSpectrum hAuxKernel hReplicas hGeometry
  have hAuxPath : AuxPathStatement := H.fromAuxPath hAuxKernel hCascadeMarking hGaussian hGauge hBrascamp hTorusSpectrum hReplicas hGeometry
  have hPinRemoval : PinRemovalStatement := H.fromPinRemoval hAuxKernel hHeat hGaussian hSpinKernel hReplicas
  have hPinLikelihood : PinLikelihoodStatement := H.fromPinLikelihood hAuxKernel hGaussian hSpinKernel hTorusProfile
  have hExchangeScore : ExchangeScoreStatement := H.fromExchangeScore hAuxKernel hHeat hSpinKernel hReplicas hTorusProfile
  have hProfile : ProfileStatement := H.fromProfile hSpinKernel hReplicas hGaussian hNormalRealization hCavityEvaluation
  have hFactor : FactorStatement := H.fromFactor hGaussian hGauge hMaxima hReplicas
  have hDirecting : DirectingStatement := H.fromDirecting hHilbertRepresentation hCascadeClassification hReplicas hWeakLaws
  have hFiniteRecursion : FiniteRecursionStatement := H.fromFiniteRecursion hCavityEvaluation hNormalRealization hScalarSmoothing hCascadeClassification hCascadeMarking hCascadeSamples hAtomicApproximation hGaussian hWeakLaws hReplicas
  have hLocalChain : LocalChainStatement := H.fromLocalChain hTorusSpectrum hSpectralMoments hAuxKernel hGeometry hReplicas hTorusProfile
  have hAuxLevel : AuxLevelStatement := H.fromAuxLevel hAuxPath hGaussian hTorusSpectrum hAuxKernel hScales hGeometry
  have hSingleTransfer : SingleTransferStatement := H.fromSingleTransfer hAuxPath hAuxKernel hBrascamp hGaussian hGauge hGeometry hTorusProfile
  have hPinSeries : PinSeriesStatement := H.fromPinSeries hExchangeScore hAuxKernel hHeat hGaussian hSpinKernel hReplicas hScales hTorusProfile
  have hRetentionIdentity : RetentionIdentityStatement := H.fromRetentionIdentity hGaussian hSpinKernel hProfile hConcavity
  have hSensitivity : SensitivityStatement := H.fromSensitivity hGaussian hSpinKernel hReplicas hGauge hBrascamp hProfile
  have hBranch : BranchStatement := H.fromBranch hFactor hSpinKernel hReplicas hGaussian hProfile hGauge
  have hParisiConvexity : ParisiConvexityStatement := H.fromParisiConvexity hFiniteRecursion hAtomicApproximation hGaussian hScalarSmoothing
  have hGuerraFinite : GuerraFiniteStatement := H.fromGuerraFinite hWeightedInterpolation hNormalRealization hFiniteRecursion hCascadeMarking hPoissonWeights hAtomicApproximation hGaussian hScalarSmoothing
  have hPinCoefficients : PinCoefficientsStatement := H.fromPinCoefficients hSingleTransfer hPinLikelihood hPinRemoval hGaussian hScales hGeometry
  have hColumnSwap : ColumnSwapStatement := H.fromColumnSwap hLocalChain hPinSeries hAuxKernel hTorusSpectrum hScales hGeometry
  have hRegression : RegressionStatement := H.fromRegression hBranch hShiftedFields hGauge hBrascamp hGaussian hProfile hReplicas
  have hParisiMinimum : ParisiMinimumStatement := H.fromParisiMinimum hParisiConvexity hFiniteRecursion hWeakLaws
  have hGuerra : GuerraStatement := H.fromGuerra hGuerraFinite hFiniteRecursion hAtomicApproximation hGaussian hSpinKernel
  have hPinProducts : PinProductsStatement := H.fromPinProducts hPinCoefficients hPinLikelihood hPinRemoval hGaussian hReplicas hScales
  have hSwapRemainder : SwapRemainderStatement := H.fromSwapRemainder hColumnSwap hLocalChain hPinSeries hExchangeScore hAuxKernel hReplicas
  have hTypical : TypicalStatement := H.fromTypical hRegression hProfile hWeakLaws hCascadeClassification
  have hAtVariation : AtVariationStatement := H.fromAtVariation hAtFixedPoint hFiniteRecursion hParisiMinimum hGaussian
  have hAtCurvature : AtCurvatureStatement := H.fromAtCurvature hAtFixedPoint hFiniteRecursion hParisiMinimum hGaussian
  have hPermutations : PermutationsStatement := H.fromPermutations hProfile hConcavity hGuerra hParisiMinimum
  have hStarGeometry : StarGeometryStatement := H.fromStarGeometry hPinProducts hGeometry hReplicas hScales
  have hTaylorExpansion : TaylorExpansionStatement := H.fromTaylorExpansion hSwapRemainder hExchangeScore hPinSeries hLocalChain hAuxKernel hTorusSpectrum hScales hGeometry
  have hAtCriterion : AtCriterionStatement := H.fromAtCriterion hAtVariation hAtCurvature
  have hLower : LowerStatement := H.fromLower hProfile hPermutations hTypical hCavityEvaluation hFiniteRecursion hParisiMinimum hCascadeClassification hWeakLaws
  have hOddExpansion : OddExpansionStatement := H.fromOddExpansion hTaylorExpansion hColumnSwap hLocalChain hTorusSpectrum hAuxKernel hScales
  have hRetention : RetentionStatement := H.fromRetention hRetentionIdentity hLower hPermutations
  have hStability : StabilityStatement := H.fromStability hSensitivity hProfile hCavityEvaluation hFiniteRecursion hTypical hLower hCascadeClassification hWeakLaws
  have hOddIteration : OddIterationStatement := H.fromOddIteration hOddExpansion hLocalChain hPinSeries hAuxKernel hScales
  have hNearFull : NearFullStatement := H.fromNearFull hRetentionIdentity hRetention hProfile hSpinKernel
  have hMomentBound : MomentBoundStatement := H.fromMomentBound hOddIteration hLocalChain hAuxLevel hStarGeometry hPinSeries hAuxKernel hScales hGeometry
  have hProfileLimit : ProfileLimitStatement := H.fromProfileLimit hTorusProfile hGeometry hReplicas hWeakLaws hUniformLimits hProfile hTypical hLower hPermutations hStability hNearFull hParisiMinimum
  have hSiteSwap : SiteSwapStatement := H.fromSiteSwap hExchangeScore hMomentBound hAuxKernel hGeometry hReplicas hScales hTorusProfile
  have hPinnedPairing : PinnedPairingStatement := H.fromPinnedPairing hMomentBound hOddIteration hLocalChain hPinSeries hAuxKernel hTorusSpectrum hScales hGeometry
  have hNeighborPair : NeighborPairStatement := H.fromNeighborPair hSiteSwap hGeometry hTorusProfile hReplicas
  have hComparisonRecursion : ComparisonRecursionStatement := H.fromComparisonRecursion hPinnedPairing hOddIteration hMomentBound hLocalChain hExchangeScore hPinSeries hAuxKernel hGeometry hScales
  have hGrowingComparison : GrowingComparisonStatement := H.fromGrowingComparison hComparisonRecursion hScheduleBounds hStarGeometry hPinSeries hAuxLevel hPinnedPairing hSpectralMoments hTorusSpectrum hLocalChain hAuxKernel hScales hGeometry
  have hCoherence : CoherenceStatement := H.fromCoherence hGrowingComparison hSpectralMoments hAuxKernel hTorusProfile hReplicas hGeometry hScales
  have hMixedPairs : MixedPairsStatement := H.fromMixedPairs hNeighborPair hCoherence hScales hTorusProfile hReplicas
  exact {
    outGeometry := hGeometry
    outSpinKernel := hSpinKernel
    outReplicas := hReplicas
    outWeakLaws := hWeakLaws
    outGaussian := hGaussian
    outScales := hScales
    outCorrelationAlgebra := hCorrelationAlgebra
    outPoissonArrival := hPoissonArrival
    outPeriodicCompactness := hPeriodicCompactness
    outGibbsSpecification := hGibbsSpecification
    outPeriodicApproximation := hPeriodicApproximation
    outQuenched := hQuenched
    outFourReplicas := hFourReplicas
    outVarianceSplit := hVarianceSplit
    outSupport := hSupport
    outBands := hBands
    outDiracTests := hDiracTests
    outAtomicApproximation := hAtomicApproximation
    outGramDuplication := hGramDuplication
    outHilbertRepresentation := hHilbertRepresentation
    outTorusProfile := hTorusProfile
    outScalarSmoothing := hScalarSmoothing
    outNormalRealization := hNormalRealization
    outAtFixedPoint := hAtFixedPoint
    outHeat := hHeat
    outChaining := hChaining
    outBrascamp := hBrascamp
    outGauge := hGauge
    outShiftedFields := hShiftedFields
    outUniformLimits := hUniformLimits
    outLength := hLength
    outTorusSpectrum := hTorusSpectrum
    outScheduleBounds := hScheduleBounds
    outSusceptibility := hSusceptibility
    outPoissonWeights := hPoissonWeights
    outGramUniqueness := hGramUniqueness
    outWindowWeights := hWindowWeights
    outGlobalJensen := hGlobalJensen
    outCavityApproximation := hCavityApproximation
    outWeightedInterpolation := hWeightedInterpolation
    outConcentration := hConcentration
    outConcavity := hConcavity
    outWindowTransfer := hWindowTransfer
    outCascadeMarking := hCascadeMarking
    outCascadeSamples := hCascadeSamples
    outAuxKernel := hAuxKernel
    outWindowCoupling := hWindowCoupling
    outCavityEvaluation := hCavityEvaluation
    outMaxima := hMaxima
    outCascadeClassification := hCascadeClassification
    outSpectralMoments := hSpectralMoments
    outAuxPath := hAuxPath
    outPinRemoval := hPinRemoval
    outPinLikelihood := hPinLikelihood
    outExchangeScore := hExchangeScore
    outProfile := hProfile
    outFactor := hFactor
    outDirecting := hDirecting
    outFiniteRecursion := hFiniteRecursion
    outLocalChain := hLocalChain
    outAuxLevel := hAuxLevel
    outSingleTransfer := hSingleTransfer
    outPinSeries := hPinSeries
    outRetentionIdentity := hRetentionIdentity
    outSensitivity := hSensitivity
    outBranch := hBranch
    outParisiConvexity := hParisiConvexity
    outGuerraFinite := hGuerraFinite
    outPinCoefficients := hPinCoefficients
    outColumnSwap := hColumnSwap
    outRegression := hRegression
    outParisiMinimum := hParisiMinimum
    outGuerra := hGuerra
    outPinProducts := hPinProducts
    outSwapRemainder := hSwapRemainder
    outTypical := hTypical
    outAtVariation := hAtVariation
    outAtCurvature := hAtCurvature
    outPermutations := hPermutations
    outStarGeometry := hStarGeometry
    outTaylorExpansion := hTaylorExpansion
    outAtCriterion := hAtCriterion
    outLower := hLower
    outOddExpansion := hOddExpansion
    outRetention := hRetention
    outStability := hStability
    outOddIteration := hOddIteration
    outNearFull := hNearFull
    outMomentBound := hMomentBound
    outProfileLimit := hProfileLimit
    outSiteSwap := hSiteSwap
    outPinnedPairing := hPinnedPairing
    outNeighborPair := hNeighborPair
    outComparisonRecursion := hComparisonRecursion
    outGrowingComparison := hGrowingComparison
    outCoherence := hCoherence
    outMixedPairs := hMixedPairs
  }

end Parisi.Contracts

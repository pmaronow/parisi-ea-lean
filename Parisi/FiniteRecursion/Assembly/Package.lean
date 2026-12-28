module
public import Parisi.FiniteRecursion.Assembly.Blocks
public import Parisi.FiniteRecursion.Assembly.Scalar
public import Parisi.FiniteRecursion.Assembly.Mark
public import Parisi.FiniteRecursion.Assembly.Evaluation
public import Parisi.FiniteRecursion.Assembly.Tail
public import Parisi.FiniteRecursion.Assembly.Closure
public import Parisi.Packages.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

theorem assemble_of_leaves
    (hWeightMeasurable : WeightMeasurableStatement)
    (hObservationMeasurable : ObservationMeasurableStatement)
    (hDrawMeasurable : DrawMeasurableStatement)
    (hGapFacts : GapFactsStatement)
    (hDepth : DepthStatement)
    (hPick : PickStatement)
    (hPack : PackStatement)
    (hReadRows : ReadRowsStatement)
    (hRowPair : RowPairStatement)
    (hCovariance : CovarianceStatement)
    (hSampleMaps : SampleMapsStatement)
    (hSampleKernel : SampleKernelStatement)
    (hArrayExpand : ArrayExpandStatement)
    (hLeading : LeadingStatement)
    (hPrivateTest : PrivateTestStatement)
    (hPairs : PairsStatement)
    (hPairTest : PairTestStatement)
    (hMixtureExpand : MixtureExpandStatement)
    (hChangeOrder : ChangeOrderStatement)
    (hScalarWeak : ScalarWeakStatement)
    (hPenalty : PenaltyStatement)
    (hScalarTerminal : ScalarTerminalStatement)
    (hSupportFinite : SupportFiniteStatement)
    (hShiftedStep : ShiftedStepStatement)
    (hScalarCell : ScalarCellStatement)
    (hNoMass : NoMassStatement)
    (hFirstGap : FirstGapStatement)
    (hSuffix : SuffixStatement)
    (hListStart : ListStartStatement)
    (hAtomGaps : AtomGapsStatement)
    (hTerminalBound : TerminalBoundStatement)
    (hNormalMoment : NormalMomentStatement)
    (hLinearEnvelope : LinearEnvelopeStatement)
    (hCoshEnvelope : CoshEnvelopeStatement)
    (hConsLinear : ConsLinearStatement)
    (hCoshStep : CoshStepStatement)
    (hRecLipschitz : RecLipschitzStatement)
    (hRecSteps : RecStepsStatement)
    (hLinearStep : LinearStepStatement)
    (hLinearRec : LinearRecStatement)
    (hTwoSigns : TwoSignsStatement)
    (hMassSplit : MassSplitStatement)
    (hNoiseMoment : NoiseMomentStatement)
    (hLogAt : LogAtStatement)
    (hRootIntegral : RootIntegralStatement)
    (hPathLaw : PathLawStatement)
    (hPathMoment : PathMomentStatement)
    (hFixedWeight : FixedWeightStatement)
    (hReciprocal : ReciprocalStatement)
    (hSecondMoment : SecondMomentStatement)
    (hRatioBound : RatioBoundStatement)
    (hAverageBounds : AverageBoundsStatement)
    (hGapIndicator : GapIndicatorStatement)
    (hFirstMoment : FirstMomentStatement)
    (hDrift : DriftStatement)
    (hRootLinear : RootLinearStatement)
    (hRootExp : RootExpStatement)
    (hExtensionUnique : ExtensionUniqueStatement)
    (hMomentContinuous : MomentContinuousStatement)
    (hClosedTail : ClosedTailStatement)
    (hBoundIntegrable : BoundIntegrableStatement) :
    FiniteRecursionPackageStatement := by
  intro ev normalLaw ss cl mark _samples atoms gauss _weak rep
  have fr := frozen_of_rows normalLaw hGapFacts hDepth hPick hPack hReadRows hRowPair hCovariance
  have sampledOK := sampleBlocks_of_conditionings rep hObservationMeasurable hDrawMeasurable
    fr hSampleMaps hSampleKernel hArrayExpand hLeading hPrivateTest hPairs hPairTest
    hMixtureExpand hChangeOrder
  have blocks := blocks_of_sample cl hWeightMeasurable hObservationMeasurable
    hDrawMeasurable sampledOK
  have cell : CellRuleStatement := hScalarCell hSupportFinite hShiftedStep
  have scalar := scalarExtension_of_cells hScalarWeak hScalarTerminal cell hNoMass
    hFirstGap hSuffix hListStart
  have cells := atomSteps_of_cells ss hScalarTerminal cell hNoMass hFirstGap hAtomGaps
  have marks := markValue_of_envelope mark hTerminalBound hNormalMoment hCoshEnvelope
  have tilts := markTilt_of_envelope mark hNormalMoment hLinearEnvelope
  have root := rootValue_of_mark marks tilts hObservationMeasurable hNormalMoment
    hGapFacts hNoiseMoment hTwoSigns hMassSplit hLogAt
  have avg := rootAverage_of_blocks ev cl atoms blocks root hRootIntegral
  have atom := atomicValue_of_recursion atoms ss hGapFacts hTerminalBound hConsLinear
    hCoshStep hRecLipschitz hRecSteps cells avg
  have lin := linearMean_of_rec tilts hConsLinear hNormalMoment hLinearStep hLinearRec
  have tm := treeMoment_of_paths gauss hPathLaw hPathMoment hFixedWeight tilts
  have point := pointTail_of_masses tilts hMassSplit hReciprocal hSecondMoment hRatioBound
  have inner := innerTail_of_point marks lin tm point hAverageBounds
  have error := atomicTail_of_inner atoms hGapFacts hNormalMoment hAverageBounds avg
    inner hRootLinear hRootExp hGapIndicator hFirstMoment hDrift
  have cont := continuousCavity_of_classification cl ev
  have cav := cavityIdentity_of_dense atoms cont scalar atom
  have identified := identification_of_extension atoms hExtensionUnique scalar cav
  have tail := tail_of_closed cl ev atoms cont identified hMomentContinuous error hClosedTail
  have dom := domination_of_evaluation cl ev hTerminalBound identified
  have fc := fieldContinuity_of_dominated identified dom hBoundIntegrable
  exact finiteRecursion_of_extension identified (recursionUnique_of_identification identified fc)
    (functionalContinuity_of_penalty fc hPenalty) tail

end Parisi.FiniteRecursion

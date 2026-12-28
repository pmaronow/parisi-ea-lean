module
public import Parisi.AuxKernel.Assembly.Results
public import Parisi.Packages.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

theorem auxKernelPackage_of_results (h : AKResultsStatement) : AuxKernelPackageStatement :=
  fun hw hg hs hr ht hd => (h hw hg hs hr ht hd).1

theorem auxKernelPackage_of_leaves
    (hGrid : AKGridStatement)
    (hTwistMeas : AKTwistMeasStatement)
    (hCountableIntegral : AKCountableIntegralStatement)
    (hPinnedAtom : AKPinnedAtomStatement)
    (hCylinder : AKCylinderStatement)
    (hEvalBound : AKEvalBoundStatement)
    (hZeroLaw : AKZeroLawStatement)
    (hColumns : AKColumnsStatement)
    (hIidPerm : AKIidPermStatement)
    (hTreePerm : AKTreePermStatement)
    (hExtraEquiv : AKExtraEquivStatement)
    (hPinMap : AKPinMapStatement)
    (hStepIdentity : AKStepIdentityStatement)
    (hPathSum : AKPathSumStatement)
    (hPathProjection : AKPathProjectionStatement)
    (hStackRow : AKStackRowStatement)
    (hPathSiteLaw : AKPathSiteLawStatement)
    (hFlatMarks : AKFlatMarksStatement)
    (hIidPair : AKIidPairStatement)
    (hSumCov : AKSumCovStatement)
    (hProfileLaw : AKProfileLawStatement)
    (hAddLaw : AKAddLawStatement)
    (hExpMean : AKExpMeanStatement)
    (hBoxes : AKBoxesStatement)
    (hCutMeas : AKCutMeasStatement)
    (hCutSupport : AKCutSupportStatement)
    (hCutMass : AKCutMassStatement)
    (hCutIntegral : AKCutIntegralStatement)
    (hAtomLimit : AKAtomLimitStatement)
    (hExpWindow : AKExpWindowStatement)
    (hApplyWindow : AKApplyWindowStatement)
    (hVarianceCap : AKVarianceCapStatement)
    (hProductExp : AKProductExpStatement)
    (hReference : AKReferenceStatement)
    (hRound : AKRoundStatement)
    (hLift : AKLiftStatement)
    (hRescale : AKRescaleStatement)
    (hRoot : AKRootStatement)
    (hSlot : AKSlotStatement)
    (hReindex : AKReindexStatement)
    (hCurry : AKCurryStatement)
    (hMassStep : AKMassStepStatement)
    (hTag : AKTagStatement)
    (hPackStep : AKPackStepStatement)
    (hTagWeight : AKTagWeightStatement)
    (hChildSplit : AKChildSplitStatement)
    (hEnvelope : AKEnvelopeStatement)
    (hSend : AKSendStatement)
    (hCoordinate : AKCoordinateStatement)
    (hInteger : AKIntegerStatement) : AuxKernelPackageStatement :=
  auxKernelPackage_of_results (akResults_of_leaves
    hGrid hTwistMeas hCountableIntegral hPinnedAtom hCylinder hEvalBound
    hZeroLaw hColumns hIidPerm hTreePerm hExtraEquiv hPinMap
    hStepIdentity hPathSum hPathProjection hStackRow hPathSiteLaw hFlatMarks
    hIidPair hSumCov hProfileLaw hAddLaw hExpMean hBoxes
    hCutMeas hCutSupport hCutMass hCutIntegral hAtomLimit hExpWindow
    hApplyWindow hVarianceCap hProductExp hReference hRound hLift
    hRescale hRoot hSlot hReindex hCurry hMassStep
    hTag hPackStep hTagWeight hChildSplit hEnvelope hSend
    hCoordinate hInteger)

end Parisi

module
public import Parisi.AuxKernel.Statements.Results
public import Parisi.AuxKernel.Assembly.Kernel
public import Parisi.AuxKernel.Assembly.Transport
public import Parisi.AuxKernel.Assembly.Fields
public import Parisi.AuxKernel.Assembly.Cuts
public import Parisi.AuxKernel.Assembly.Moments
public import Parisi.AuxKernel.Assembly.Forest
public import Parisi.AuxKernel.Assembly.Labels
public import Parisi.AuxKernel.Assembly.Adapters

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

theorem akInterface_of_parts (hd : AKGridStatement) (hg : AKGoodStatement)
    (hk : AKKernelStatement) (ho : AKOriginalStatement)
    (ht : AKSymmetryStatement) : AuxKernelStatement := by
  intro p d L
  obtain ⟨hceil,hδ,hv,hvar⟩ := hd d
  exact ⟨hceil, hδ, hv, hvar, hg d L, hk p d L, ho p d L, ht p d L⟩

theorem akTools_of_parts (hs : AKSiteFieldStatement) (hc : AKFieldCovStatement)
    (hm : AKLeafAverageStatement) (hf : AKFixedGoodStatement) (ha : AKMarginalStatement)
    (hl : AKCutLawStatement) (ht : AKCutSpinStatement) (hd : AKScaleDerivStatement)
    (he : AKExtraMomentsStatement) (hz : AKZGoodStatement) (hr : AKRealMomentsStatement)
    (hu : AKReferenceLawStatement) (hp : AKPinMomentsStatement) : AKToolsStatement :=
  ⟨hs, hc, hm, hf, ha, hl, ht, hd, he, hz, hr, hu, hp⟩

theorem akResults_of_leaves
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
    (hInteger : AKIntegerStatement) : AKResultsStatement := by
  intro hw hg hs hr ht _hgeom
  have hmeas := akExtraMeas_of_countable hTwistMeas hCountableIntegral
  have hkernel := akKernel_of_energy hs (akEnergyMeas_of_extra hmeas)
  have heval := akEval_of_cylinder hr hCylinder hEvalBound
  have horig := akOriginal_of_zero hs ht hZeroLaw heval
  have hdata := akData_of_permutations (akPhysical_of_columns hColumns) hIidPerm hTreePerm hExtraEquiv
  have hsym := akSymmetry_of_transport hs hPinnedAtom hkernel heval hdata hPinMap akReplicaMap
  have hstep := akStepLaw_of_identity hg hGrid hStepIdentity
  have hsplit := akForestSplit_of_reindex hRoot hSlot hReindex hCurry
  have hpack := akPackLaw_of_split akCloud hsplit hPackStep
  have hweights := akWeightsMap_of_pack hw hTag (akPackMass_of_step hMassStep) hTagWeight
  have hcouple := akCoupling_of_repacking hGrid hpack hweights (akVertices_of_split hChildSplit)
    hSend hstep hPathSum
  have hraw := akRawGood_of_coordinates hGrid hstep hEnvelope hcouple hCoordinate
  have hgood := akGood_of_raw (akRealizeLaw_of_weights hw hGrid) hmeas hraw
  refine ⟨akInterface_of_parts hGrid hgood hkernel horig hsym, ?_⟩
  have hsite := akSiteField_of_projection hg hPathProjection hPathSiteLaw
  have hcov := akFieldCov_of_pairs hGrid (akMarkPair_of_flat hFlatMarks hIidPair) hSumCov
  have htw := akTwistLaw_of_projection hg hGrid hStepIdentity hPathProjection hPathSum hStackRow
  have hmean := akLeafAverage_of_twist htw hGrid hExpMean
  have hfixed := akFixedGood_of_mean hmean
  have hcuts := akCutLaw_of_boxes hBoxes hCutMeas hCutSupport hCutMass hCutIntegral
  have hcutspin := akCutSpin_of_integrals hs hPinnedAtom hcuts hAtomLimit
  have hder := akScaleDeriv_of_fixed hfixed akScaleIdentity hExpWindow hApplyWindow
  have hjoint := akJointLaw_of_add hg hProfileLaw htw hAddLaw
  have hz := akZGood_of_joint hjoint hfixed hProductExp
  have href := akReferenceLaw_of_product hs hPinnedAtom hReference hfixed hProductExp
  have hextra := akExtraMoments_of_integer htw hfixed hmeas hInteger hRound hLift
  have hreal := akRealMoments_of_integer hjoint hz hInteger hRound hLift
  have hpin := akPinMoments_of_real hGrid hVarianceCap href hz hRescale hreal
  exact akTools_of_parts hsite hcov hmean hfixed (akMarginal_of_atoms hs hPinnedAtom)
    hcuts hcutspin hder hextra hz hreal href hpin

end Parisi

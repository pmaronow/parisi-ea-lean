module
public import Parisi.Packages.Interface
public import Parisi.ColumnSwap.Assembly.Columns
public import Parisi.ColumnSwap.Assembly.Local
public import Parisi.ColumnSwap.Assembly.Shorten
public import Parisi.ColumnSwap.Assembly.Exchange
public import Parisi.ColumnSwap.Assembly.Reduction

public section
namespace Parisi
open Spatial ColumnSwap Contracts Filter

theorem columnSwapPackage_of_results (sc : csScalesStatement) (dist : csDistanceStatement)
    (columns : csColumnsStatement) (short : csShortFactsStatement)
    (pinned : csShortPinFactsStatement) : ColumnSwapPackageStatement := by
  intro localChain pinSeries aux spectral _ geom
  have ready : ∀ᶠ d : Dim in atTop, ∀ L : Side,
      distOK d L ∧ scalesOK d ∧ chainFacts d L ∧ SpectrumFacts d L := by
    filter_upwards [sc, localChain.2.1, spectral] with d hs hc ht
    exact fun L => ⟨dist geom d L, hs L (ht L), hc L, ht L⟩
  constructor
  · refine ready.mono ?_
    intro d h L
    exact columns (h L).2.1 (h L).2.2.1
  intro p
  constructor
  · refine ready.mono ?_
    intro d h L
    obtain ⟨hd, hs, hc, _⟩ := h L
    exact short hd hs hc (aux p d L) (columns hs hc)
  intro A hA
  obtain ⟨_, _, _, grown⟩ := pinSeries p
  obtain ⟨D, hD, hp⟩ := grown A hA
  refine ⟨enlarged A D, by unfold enlarged; positivity, ready.mono ?_⟩
  intro d h L
  obtain ⟨hd, hs, hc, ht⟩ := h L
  exact pinned hD hd hs hc ht (aux p d L) (fun i B m n hr => (hp d L i B m n hr).1)

theorem columnSwapPackage_of_leaves
    (hOffsets : csOffsetsStatement)
    (hAtomChange : csAtomChangeStatement)
    (hEnvelopeSum : csEnvelopeSumStatement)
    (hEnvelopePoint : csEnvelopePointStatement)
    (hReindex : csReindexStatement)
    (hSchur : csSchurStatement)
    (hActMul : csActMulStatement)
    (hBilinear : csBilinearStatement)
    (hCutWidths : csCutWidthsStatement)
    (hCutShape : csCutShapeStatement)
    (hPushPieces : csPushPiecesStatement)
    (hConsDiff : csConsDiffStatement)
    (hScales : csScalesStatement)
    (hSuffix : csSuffixStatement)
    (hTriangle : csTriangleStatement)
    (hOpSum : csOpSumStatement)
    (hOpRow : csOpRowStatement)
    (hPerturb : csPerturbStatement)
    (hSmallPower : csSmallPowerStatement)
    (hColumnRates : csColumnRatesStatement)
    (hEmpty : csEmptyStatement)
    (hFormBound : csFormBoundStatement)
    (hProduct : csProductStatement)
    (hScaleForm : csScaleFormStatement)
    (hOffsetRadius : csOffsetRadiusStatement)
    (hTurnMove : csTurnMoveStatement)
    (hAtomDiff : csAtomDiffStatement)
    (hSwappedForm : csSwappedFormStatement)
    (hTranslatedForm : csTranslatedFormStatement)
    (hOffsetSum : csOffsetSumStatement)
    (hAtomSum : csAtomSumStatement)
    (hRegroup : csRegroupStatement)
    (hReflectForm : csReflectFormStatement)
    (hReflectConv : csReflectConvStatement)
    (hReflectChain : csReflectChainStatement)
    (hConjugate : csConjugateStatement)
    (hNormalize : csNormalizeStatement)
    (hEndAction : csEndActionStatement)
    (hEndNode : csEndNodeStatement)
    (hPieceAction : csPieceActionStatement)
    (hCollect : csCollectStatement)
    (hCost : csCostStatement)
    (hResidual : csResidualStatement)
    (hRowError : csRowErrorStatement)
    (hAmbient : csAmbientStatement)
    (hRestricted : csRestrictedStatement)
    (hInner : csInnerStatement)
    (hWeight : csWeightStatement)
    (hIntegrate : csIntegrateStatement)
    (hFirstMatrix : csFirstMatrixStatement)
    (hTranslateConv : csTranslateConvStatement)
    (hTranslateMatrix : csTranslateMatrixStatement)
    (hTranslateNode : csTranslateNodeStatement)
    (hAtOrigin : csAtOriginStatement)
    (hPoint : csPointStatement)
    (hChangeSlots : csChangeSlotsStatement)
    (hCombinationSlots : csCombinationSlotsStatement)
    (hRestSlots : csRestSlotsStatement)
    (hLinear : csLinearStatement)
    (hListEval : csListEvalStatement)
    (hRowOsc : csRowOscStatement)
    (hOscMean : csOscMeanStatement)
    (hJointCS : csJointCSStatement)
    (hRmsBound : csRmsBoundStatement)
    (hCompare : csCompareStatement)
    (hAverageError : csAverageErrorStatement)
    (hLogCost : csLogCostStatement)
    (hBudget : csBudgetStatement) : ColumnSwapPackageStatement := by
  have hEnvelope : csEnvelopeStatement := csEnvelope_of_atoms hOffsets hAtomChange hEnvelopeSum
    hEnvelopePoint
  have hDelta : csDeltaStatement := csDelta_of_envelope hEnvelope hReindex
  have hCutNorm : csCutNormStatement := csCutNorm_of_schur hDelta hSchur hActMul hBilinear
  have hTelescope : csTelescopeStatement := csTelescope_of_cons hPushPieces hConsDiff
  have hContract : csContractStatement := csContract_of_bounds
  have hPieceDiff : csPieceDiffStatement := csPieceDiff_of_distrib
  have hPieceBounds : csPieceBoundsStatement := csPieceBounds_of_cut hCutWidths hCutShape
    hContract hSuffix hCutNorm hPieceDiff
  have hSumDiff : csSumDiffStatement := csSumDiff_of_list
  have hTotals : csTotalsStatement := csTotals_of_pieces hCutWidths hTelescope hPieceBounds
    hTriangle hOpSum hSumDiff
  have hColumns : csColumnsStatement := csColumns_of_totals hTotals hTriangle hOpRow hPerturb
    hSmallPower hColumnRates hEmpty
  have hDistance : csDistanceStatement := csDistance_of_geometry
  have hTerm : csTermStatement := csTerm_of_products hOffsets hOffsetRadius hTurnMove hAtomDiff
    hSwappedForm hTranslatedForm hProduct
  have hLocalize : csLocalizeStatement := csLocalize_of_terms hOffsets hAtomChange hTerm
    hOffsetSum hAtomSum hRegroup
  have hOdd : csOddStatement := csOdd_of_reflection hReflectForm hReflectConv hReflectChain
    hConjugate
  have hAbsorb : csAbsorbStatement := csAbsorb_of_product hProduct
  have hChild : csChildStatement := csChild_of_local hCutWidths hCutShape hLocalize hOdd
    hFormBound hScaleForm hNormalize hAbsorb hEndAction hEndNode hActMul hPieceAction
  have hRetain : csRetainStatement := csRetain_of_children hCutWidths hChild hCollect hCost
  have hShorten : csShortenStatement := csShorten_of_replacement hRetain hTotals hFormBound hCost
    hResidual
  have hCorrectionRep : csCorrectionRepStatement := csCorrectionRep_of_local hLocalize hScaleForm
    hCost
  have hCorrectionError : csCorrectionErrorStatement := csCorrectionError_of_rows hDelta hSuffix
    hFormBound hCost hRowError
  have hCorrection : csCorrectionStatement := csCorrection_of_rep hCorrectionRep hCorrectionError
  have hLaws : csLawsStatement := csLaws_of_integrals hAmbient hRestricted hInner hWeight
    hIntegrate
  have hFirstNode : csFirstNodeStatement := csFirstNode_of_matrix hFormBound hFirstMatrix
  have hFirstInteraction : csFirstInteractionStatement := csFirstInteraction_of_matrix hFormBound
    hFirstMatrix
  have hPinnedNode : csPinnedNodeStatement := csPinnedNode_of_translation hFormBound hFirstNode
    hTranslateConv hTranslateMatrix hTranslateNode hAtOrigin
  have hSplit : csSplitStatement := csSplit_of_point hPoint hFormBound hFirstMatrix hFirstNode
    hFirstInteraction hChangeSlots hCombinationSlots hRestSlots hLinear hListEval
  have hOscBound : csOscBoundStatement := csOscBound_of_row hFormBound hFirstMatrix hChangeSlots
    hRowOsc hOscMean
  have hPairError : csPairErrorStatement := csPairError_of_rms hJointCS hRmsBound
  have hAbsMean : csAbsMeanStatement := csAbsMean_of_pair hPairError hRmsBound
  have hPinError : csPinErrorStatement := csPinError_of_compare hFormBound hCompare hAbsMean
  have hOriginError : csOriginErrorStatement := csOriginError_of_average hFormBound hFirstMatrix
    hChangeSlots hAtOrigin hAverageError
  have hListPin : csListPinStatement := csListPin_of_nodes hPinnedNode
  have hShortFacts : csShortFactsStatement := csShortFacts_of_split hShorten hLaws hSplit
    hOscBound hPairError
  have hPinEval : csPinEvalStatement := csPinEval_of_split hLaws hFormBound hPinnedNode hListPin
    hSplit hOriginError hPinError
  have hShortPinFacts : csShortPinFactsStatement := csShortPinFacts_of_eval hShorten hCorrection
    hPinEval hLogCost hBudget
  exact columnSwapPackage_of_results hScales hDistance hColumns hShortFacts hShortPinFacts

end Parisi

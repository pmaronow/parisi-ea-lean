module
public import Parisi.TaylorExpansion.Assembly.Absorption
public import Parisi.TaylorExpansion.Assembly.Forms
public import Parisi.TaylorExpansion.Assembly.Expectation
public import Parisi.TaylorExpansion.Assembly.Jets
public import Parisi.TaylorExpansion.Assembly.Growth
public import Parisi.TaylorExpansion.Assembly.Correction
public import Parisi.TaylorExpansion.Assembly.Evaluation
public import Parisi.TaylorExpansion.Assembly.Errors
public import Parisi.TaylorExpansion.Assembly.Conclusion
public import Parisi.Packages.Interface
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial Contracts Filter

theorem taylorExpansionPackage_of_steps (prepare : TayPreparedStatement)
    (free : TayFreeFactsStatement) (pin : TayPinnedFactsStatement) (price : TayPriceStatement) :
    TaylorExpansionPackageStatement := by
  intro remainder scoreInput seriesInput chains aux spectrum _ geom p
  obtain ⟨c, hc, hfree, hpin⟩ := remainder p
  obtain ⟨X, hx, hbuild⟩ := prepare scoreInput seriesInput chains aux spectrum geom p
  let C := max c (8*X)
  have hcc : c ≤ C := le_max_left _ _
  have hxc : 8*X ≤ C := le_max_right _ _
  refine ⟨C, hc.trans_le hcc, ?_, ?_⟩
  · apply (hbuild.and hfree).mono
    rintro d ⟨hb, ht⟩ L
    exact free p d L c C X hc hcc hx hxc (hb L) (fun i => (ht L i).2)
  · intro A ha
    obtain ⟨D, hd, hp⟩ := hpin A ha
    have hx' : 1 ≤ 8*X := one_le_mul_of_one_le_of_one_le (by norm_num) hx
    obtain ⟨J, hj, hprice⟩ := price (8*X) D A hx' hd ha
    refine ⟨J, hj, ?_⟩
    apply (hbuild.and hp).mono
    rintro d ⟨hb, ht⟩ L
    exact pin geom p d L C X D J A hx hxc hprice (hb L) (ht L)

theorem taylorExpansionPackage_of_leaves
    (hLogPrice : TayLogPriceStatement)
    (hLogRegime : TayLogRegimeStatement)
    (hFormWeaken : TayFormWeakenStatement)
    (hFormAdd : TayFormAddStatement)
    (hFormMul : TayFormMulStatement)
    (hFormScale : TayFormScaleStatement)
    (hFormMove : TayFormMoveStatement)
    (hFormSwap : TayFormSwapStatement)
    (hFormBound : TayFormBoundStatement)
    (hLeafMass : TayLeafMassStatement)
    (hWeightMap : TayWeightMapStatement)
    (hCylinder : TayCylinderStatement)
    (hDominated : TayDominatedStatement)
    (hLift : TayLiftStatement)
    (hJRowLabels : TayJRowLabelsStatement)
    (hJRowMass : TayJRowMassStatement)
    (hJRowValue : TayJRowValueStatement)
    (hJPushLabels : TayJPushLabelsStatement)
    (hJPushMass : TayJPushMassStatement)
    (hJPushValue : TayJPushValueStatement)
    (hJJoinLabels : TayJJoinLabelsStatement)
    (hJJoinMass : TayJJoinMassStatement)
    (hJJoinValue : TayJJoinValueStatement)
    (hJEnvelope : TayJEnvelopeStatement)
    (hJProductBound : TayJProductBoundStatement)
    (hJPriceSum : TayJPriceSumStatement)
    (hJScoreFirst : TayJScoreFirstStatement)
    (hJDerivStep : TayJDerivStepStatement)
    (hJScaleStep : TayJScaleStepStatement)
    (hJMeanSum : TayJMeanSumStatement)
    (hJSubtract : TayJSubtractStatement)
    (hJSeries : TayJSeriesStatement)
    (hGKernel : TayGKernelStatement)
    (hGWeights : TayGWeightsStatement)
    (hGRowEq : TayGRowEqStatement)
    (hGStencil : TayGStencilStatement)
    (hGPhi : TayGPhiStatement)
    (hGRowOdd : TayGRowOddStatement)
    (hGProducts : TayGProductsStatement)
    (hGPoly : TayGPolyStatement)
    (hGMultiplier : TayGMultiplierStatement)
    (hGConv : TayGConvStatement)
    (hGInput : TayGInputStatement)
    (hGAppend : TayGAppendStatement)
    (hGAction : TayGActionStatement)
    (hGIdentity : TayGIdentityStatement)
    (hGList : TayGListStatement)
    (hGBudget : TayGBudgetStatement)
    (hCReindex : TayCReindexStatement)
    (hCCard : TayCCardStatement)
    (hCGeometry : TayCGeometryStatement)
    (hCInteractionRep : TayCInteractionRepStatement)
    (hCInteractionError : TayCInteractionErrorStatement)
    (hCPartRep : TayCPartRepStatement)
    (hCPartError : TayCPartErrorStatement)
    (hCSumRep : TayCSumRepStatement)
    (hCSumError : TayCSumErrorStatement)
    (hCCost : TayCCostStatement)
    (hFormFirst : TayFormFirstStatement)
    (hChainFirst : TayChainFirstStatement)
    (hListFirst : TayListFirstStatement)
    (hGather : TayGatherStatement)
    (hListLinear : TayListLinearStatement)
    (hReadout : TayReadoutStatement)
    (hStationary : TayStationaryStatement)
    (hChainMove : TayChainMoveStatement)
    (hProductMove : TayProductMoveStatement)
    (hFreeError : TayFreeErrorStatement)
    (hColumnSum : TayColumnSumStatement)
    (hSignedMean : TaySignedMeanStatement)
    (hMissFirst : TayMissFirstStatement)
    (hRestore : TayRestoreStatement)
    (hCorrectMean : TayCorrectMeanStatement)
    (hTailChange : TayTailChangeStatement)
    (hPinChange : TayPinChangeStatement)
    (hMassChange : TayMassChangeStatement)
    : TaylorExpansionPackageStatement := by
  have builtAbsorption := tayAbsorption_of_logs
    hLogPrice hLogRegime
  have builtForms := tayForms_of_leaves
    hFormWeaken hFormAdd hFormMul hFormScale hFormMove
    hFormSwap hFormBound
  have builtExpectation := tayLinear_of_leaves
    hLeafMass hWeightMap hCylinder hDominated hLift
  have builtJets := tayJets_of_leaves
    hJRowLabels hJRowMass hJRowValue hJPushLabels hJPushMass
    hJPushValue hJJoinLabels hJJoinMass hJJoinValue hJEnvelope
    hJProductBound hJPriceSum hJScoreFirst hJDerivStep hJScaleStep
    hJMeanSum hJSubtract hJSeries
  have builtGrowth := tayGrowth_of_leaves
    hGKernel hGWeights hGRowEq hGStencil hGPhi
    hGRowOdd hGProducts hGPoly hGMultiplier hGConv
    hGInput hGAppend hGAction hGIdentity hGList
    hGBudget
  have builtCorrection := tayCorrection_of_leaves
    hCReindex hCCard hCGeometry hCInteractionRep hCInteractionError
    hCPartRep hCPartError hCSumRep hCSumError hCCost
  have slots := taySlots_of_fields hFormFirst hChainFirst
  have evaluate := tayEvaluates_of_readout hGKernel hGConv hChainMove hProductMove
    hListFirst hGather hListLinear hReadout
  have pinError := tayPinError_of_signed_mean hColumnSum hSignedMean hMissFirst hRestore hCorrectMean
  have prepare := tayPrepared_of_steps builtJets builtForms builtGrowth builtExpectation slots
    hStationary evaluate hFreeError pinError
  exact taylorExpansionPackage_of_steps prepare
    (tayFreeFacts_of_errors hMassChange hTailChange)
    (tayPinnedFacts_of_errors hMassChange builtCorrection)
    (tayPrice_of_absorption builtAbsorption hPinChange)

end Parisi

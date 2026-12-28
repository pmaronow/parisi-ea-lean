module
public import Parisi.ComparisonRecursion.Assembly.Expect
public import Parisi.ComparisonRecursion.Assembly.Scale
public import Parisi.ComparisonRecursion.Assembly.Positive
public import Parisi.ComparisonRecursion.Assembly.Words
public import Parisi.ComparisonRecursion.Assembly.Orders
public import Parisi.ComparisonRecursion.Assembly.Path
public import Parisi.ComparisonRecursion.Assembly.Telescope
public import Parisi.Packages.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

theorem comparisonRecursionPackage_of_steps (hb : CRBaseStatement)
    (hp : CRPrepareStatement) (hr : CRRecursionStatement) :
    ComparisonRecursionPackageStatement := by
  intro pair odd mom chain score pins aux geo _scales p
  obtain ⟨c, _, h⟩ := hp pair odd mom chain score pins aux geo p
  refine ⟨fun d L B => ((hb aux p d L).sup B).1, c+1, Nat.succ_pos _, ?_⟩
  intro A hA
  obtain ⟨K, hK, hdata⟩ := h A hA
  refine ⟨11*K, mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hK), ?_⟩
  filter_upwards [hdata] with d hd
  exact fun L => hr p d L c A K (hd L)

theorem comparisonRecursionPackage_of_leaves
    (hFactor : CRFactorStatement)
    (hIid : CRIidStatement)
    (hIntegrable : CRIntegrableStatement)
    (hAlgebra : CRAlgebraStatement)
    (hSupremum : CRSupremumStatement)
    (hLocal : CRLocalStatement)
    (hThreshold : CRThresholdStatement)
    (hRange : CRRangeStatement)
    (hSize : CRSizeStatement)
    (hWordCost : CRWordCostStatement)
    (hStepRegime : CRStepRegimeStatement)
    (hWide : CRWideStatement)
    (hRoom : CRRoomStatement)
    (hMonotone : CRMonotoneStatement)
    (hFinish : CRFinishStatement)
    (hPair : CRPairStatement)
    (hMoment : CRMomentStatement)
    (hPad : CRPadStatement)
    (hList : CRListStatement)
    (hSubtract : CRSubtractStatement)
    (hIterationError : CRIterationErrorStatement)
    (hRaise : CRRaiseStatement)
    (hRepLinear : CRRepLinearStatement)
    (hRepSum : CRRepSumStatement)
    (hRepMul : CRRepMulStatement)
    (hRepPad : CRRepPadStatement)
    (hRepFirst : CRRepFirstStatement)
    (hRepUnit : CRRepUnitStatement)
    (hPhi : CRPhiStatement)
    (hNeighbor : CRNeighborStatement)
    (hRowBuild : CRRowBuildStatement)
    (hPairSum : CRPairSumStatement)
    (hScoreIdentity : CRScoreIdentityStatement)
    (hCoeff : CRCoeffStatement)
    (hScoreBuild : CRScoreBuildStatement)
    (hJetBuild : CRJetBuildStatement)
    (hTranslation : CRTranslationStatement)
    (hConv : CRConvStatement)
    (hSplit : CRSplitStatement)
    (hInputs : CRInputsStatement)
    (hMix : CRMixStatement)
    (hNormalize : CRNormalizeStatement)
    (hTermBuild : CRTermBuildStatement)
    (hJetSum : CRJetSumStatement)
    (hJetCost : CRJetCostStatement)
    (hMarginal : CRMarginalStatement)
    (hTranslatePower : CRTranslatePowerStatement)
    (hPinTwo : CRPinTwoStatement)
    (hPathPairBuild : CRPathPairBuildStatement)
    (hMaxScore : CRMaxScoreStatement)
    (hMaxJet : CRMaxJetStatement)
    (hDominate : CRDominateStatement)
    (hPairCount : CRPairCountStatement)
    (hTopSum : CRTopSumStatement)
    (hDerivative : CRDerivativeStatement)
    (hMean : CRMeanStatement)
    (hPathCost : CRPathCostStatement)
    (hPinSupport : CRPinSupportStatement)
    (hFreeze : CRFreezeStatement)
    (hMatch : CRMatchStatement)
    (hMoveBuild : CRMoveBuildStatement)
    (hSwapSites : CRSwapSitesStatement)
    (hTelescope : CRTelescopeStatement)
    (hTotal : CRTotalStatement)
    : ComparisonRecursionPackageStatement := by
  have base := crBase_of_laws (crLaws_of_integrability hFactor hIid hIntegrable hAlgebra)
    hSupremum hLocal
  have prep := crPrepare_of_inputs base (crArithmetic_of_costs hThreshold hRange hSize hWordCost)
    hStepRegime hWide
  have pos := crPositive_of_expansion hPair hMoment hPad hList hSubtract hIterationError
  have words := crWords_of_representations hRepLinear hRepSum hRepMul hRepPad hRepFirst
    hRepUnit hPhi hNeighbor hRowBuild hPairSum hScoreIdentity hCoeff hScoreBuild hJetBuild
  have retained := crRetain_of_split words hTranslation hConv hSplit hInputs hPair pos hMix
  have zero := crJetZero_of_terms words (hTermBuild words hNormalize retained) hJetSum hJetCost
  have pathPairs := hPathPairBuild hMarginal hTranslatePower hMoment hPinTwo
  have top := crTop_of_domination words pathPairs hMaxScore hMaxJet hDominate hPairCount hTopSum
  have step := crSwap_of_path words zero top hDerivative hMean hPathCost
  have general := crGeneral_of_increments hPinSupport hFreeze hMatch hMoveBuild hSwapSites
    hTelescope hTotal step
  have fit := hMonotone hRoom
  exact comparisonRecursionPackage_of_steps base prep
    (crRecursion_of_comparisons (crCase_of_fit fit) pos (hRaise fit) general hFinish)

end Parisi

module
public import Parisi.Packages.Interface
public import Parisi.OddExpansion.Assembly.Errors
public import Parisi.OddExpansion.Assembly.Finite
public import Parisi.OddExpansion.Assembly.High
public import Parisi.OddExpansion.Assembly.Blend
public import Parisi.OddExpansion.Assembly.Budgets
public import Parisi.OddExpansion.Assembly.Components
public import Parisi.OddExpansion.Assembly.Sums
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Positivity

public section
namespace Parisi
open Spatial Contracts Filter

theorem oddExpansionPackage_of_steps (hfree : oeFreeStepStatement) (hpin : oePinStepStatement) :
    OddExpansionPackageStatement := by
  intro ht hs hl hspec ha _hscales p
  obtain ⟨c, hc, ht0, ht1⟩ := ht p
  obtain ⟨hs0, hs1⟩ := hs.2 p
  have hx : ∀ᶠ d : Dim in atTop, 4 ≤ Real.log d.val :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).eventually
      (eventually_ge_atTop 4)
  refine ⟨oeCost c, by unfold oeCost; positivity, ?_, ?_⟩
  · filter_upwards [hx, hspec, hl.2.1, hl.2.2 p, hs0, ht0] with d hd hsp hch hhi hsh hta
    intro L
    exact hfree p d L c hc hd (hsp L) (ha p d L) (hl.1 d L) (hch L) (hhi L) (hsh L) (hta L)
  · intro A hA
    obtain ⟨S, hS, hsA⟩ := hs1 A hA
    obtain ⟨T, hT, htA⟩ := ht1 A hA
    refine ⟨oeExponent A S T, by unfold oeExponent; positivity, ?_⟩
    filter_upwards [hx, hspec, hsA, htA] with d hd hsp hsh hta
    intro L
    exact hpin p d L c S T A hc hS hT hd (hsp L) (ha p d L) (hl.1 d L) (hsh L) (hta L)

theorem oddExpansionPackage_of_leaves
    (exchangeJoin : oeExchangeStatement) (word : oeWordStatement)
    (logRank : oeLogRankStatement) (expRank : oeExpRankStatement)
    (weights : oeWeightsStatement) (freeArithmetic : oeFreeArithmeticStatement)
    (pinBound : oePinBoundStatement) (pinFactor : oePinFactorStatement)
    (pinProduct : oePinProductStatement) (freeTotal : oeFreeTotalStatement)
    (cylinder : oeCylinderStatement) (weightInt : oeWeightIntegralStatement)
    (outer : oeOuterStatement) (formFirst : oeFormFirstStatement)
    (shiftFirst : oeShiftFirstStatement) (matrixFirst : oeMatrixFirstStatement)
    (cs : oeCSStatement) (opMean : oeOpMeanStatement) (sample : oeSampleStatement)
    (lengthBound : oeLengthStatement) (highSize : oeHighSizeStatement)
    (listBound : oeListBoundStatement) (oscSign : oeOscStatement)
    (listScale : oeListScaleStatement) (formRules : oeFormRulesStatement)
    (validMono : oeValidMonoStatement) (correction : oeCorrectionLinearStatement)
    (halfMass : oeHalfMassStatement) (halfShape : oeHalfPinShapeStatement)
    (halfPin : oeHalfPinMassStatement) (empty : oeEmptyStatement)
    (joinPack : oeJoinPackStatement) (joinExtra : oeJoinExtraStatement)
    (finish : oeOutcomeStatement) (endMass : oeEndMassStatement)
    (parts : oePartsStatement) (applySum : oeApplySumStatement)
    (expectSum : oeExpectSumStatement) (meanSum : oeMeanSumStatement)
    (fold : oeFoldStatement) : OddExpansionPackageStatement := by
  have rankBound := oeRank_of_log_exp logRank expRank
  have freeError := oeFreeError_of_exchange exchangeJoin
    (oeFreeBound_of_arithmetic word weights freeArithmetic)
  have pinError := oePinError_of_exchange exchangeJoin pinBound
  have pinTotal := oePinTotal_of_factor pinFactor pinProduct
  have law := oeLaw_of_cylinders cylinder weightInt outer
  have applyFirst := oeApplyFirst_of_matrix formFirst matrixFirst
  have op := oeOperator_of_sample sample applyFirst cs opMean
  have signals := oeSignals_of_high listBound (oeHigh_of_operator op shiftFirst lengthBound highSize)
  have rules := oeRules_of_lists (oeListRules_of_scale listScale) formRules
  have mono := oeNodeMono_of_valid validMono
  have regular := oeRegularLinear_of_rules rules
  have pinLinear := oePinLinear_of_correction rules correction formFirst
  have merge := oeMerge_of_halfMass word rules halfMass mono
  have pinMerge := oeMergePin_of_shape_mass word rules validMono halfShape halfPin
  have orient := oeOrient_of_mono mono
  have orientPin := oeOrientPin_of_orient orient
  have root := oeRoot_of_atSite (oeAtSite_of_sum applySum expectSum formFirst applyFirst)
    formFirst meanSum
  have freeOne := oeFreeComponent_of_exchange orient merge freeError regular signals oscSign
  have pinOne := oePinComponent_of_exchange orientPin merge pinMerge pinError pinLinear validMono
  have sumFree := oeFreeSum_of_fold fold empty rules joinPack regular
  have sumPin := oePinSum_of_fold fold empty rules joinPack joinExtra pinLinear
  exact oddExpansionPackage_of_steps
    (oeFreeStep_of_components law rankBound parts root freeOne sumFree finish freeTotal oscSign)
    (oePinStep_of_components law rankBound parts root pinOne sumPin finish endMass pinTotal)

end Parisi

module
public import Parisi.PinnedPairing.Statements.Conclusion
public import Parisi.PinnedPairing.Assembly.Reduction
public import Parisi.PinnedPairing.Assembly.Fields
public import Parisi.PinnedPairing.Assembly.Summation
public import Parisi.Packages.Interface

public section
namespace Parisi
open Spatial Contracts Filter

theorem ppLocal_of_trials (laws : ppLawsStatement) (trials : ppTrialsStatement)
    (enlargeOK : ppEnlargeStatement) (bound : ppTrialBoundStatement) : ppLocalStatement := by
  intro p A C H C₀ D d L hc hh h₀ hd geo aux spec chain highOK momentsOK iter uniform law facts
    m n v R B near ext i
  obtain ⟨hm, width, rank⟩ := uniform m B.card n v R ext
  have good := laws p i aux
  obtain ⟨reg, cross⟩ := trials p i B m n v R aux geo good spec chain (highOK i) near hm.1 ext.2.1
  obtain ⟨ext₂, _, hp⟩ := enlargeOK d A m B.card n v R C ext
  constructor
  · intro F e r small ok hw
    exact bound p i B m n v R (len e.chain) A C H C₀ D (ppOrd F e)
      hc hh h₀ hd geo good spec momentsOK (highOK i) iter ext hm width rank (law i B)
      (facts i B m n hp) (reg F e r small ok hw)
  · intro sym
    have hp₂ := (enlargeOK d A m B.card 2 v R C ext₂).2.2
    exact bound p i B m 2 v R 1 A C H C₀ D (ppCross d L)
      hc hh h₀ hd geo good spec momentsOK (highOK i) iter ext₂ hm width rank (law i B)
      (facts i B m 2 hp₂) (cross sym)

theorem ppPackage_of_local (geo : ppGeometryStatement) (uniform : ppUniformStatement)
    (atSide : ppLocalStatement) : PinnedPairingPackageStatement := by
  intro moment iteration chain pin aux spectrum _scales geometry p A hA
  obtain ⟨H, hh, hm⟩ := moment p
  obtain ⟨C, _, hc, _, hi, _⟩ := iteration p
  obtain ⟨C₀, h₀, law, sum⟩ := pin p
  have hP : 1 ≤ ppLarge A C := by unfold ppLarge; omega
  obtain ⟨D, hd, facts⟩ := sum (ppLarge A C) hP
  refine ⟨ppTotal A (ppExponent A C H) D, ?_, ?_⟩
  · unfold ppTotal ppExponent
    positivity
  filter_upwards [hm, hi, chain.2.1, chain.2.2 p, spectrum, uniform A hA]
    with d mom iter ch highOK spec hu L
  exact atSide p A C H C₀ D d L hc hh h₀ hd (geo geometry d L) (aux p d L)
    (spec L) (ch L) (highOK L) (mom L) (iter L)
    (fun m b n v R => hu L m b n v R (spec L)) (law d L) (facts d L)

theorem pinnedPairingPackage_of_leaves
    (hGeometry : ppGeometryStatement)
    (hHits : ppHitsStatement)
    (hAttach : ppAttachStatement)
    (hOddForm : ppOddFormStatement)
    (hReverse : ppReverseStatement)
    (hEvenMask : ppEvenMaskStatement)
    (hHalf : ppHalfStatement)
    (hCylinder : ppCylinderStatement)
    (hIntegrals : ppIntegralsStatement)
    (hMean : ppMeanStatement)
    (hTranslate : ppTranslateStatement)
    (hCap : ppCapStatement)
    (hOddOrigin : ppOddOriginStatement)
    (hAbs : ppAbsStatement)
    (hSeries : ppSeriesStatement)
    (hForm : ppFormStatement)
    (hProjectionCov : ppProjectionCovStatement)
    (hMatrixSlots : ppMatrixSlotsStatement)
    (hAction : ppActionStatement)
    (hOddAction : ppOddActionStatement)
    (hSymmetric : ppSymmetricStatement)
    (hTranspose : ppTransposeStatement)
    (hLow : ppLowStatement)
    (hMixedAction : ppMixedActionStatement)
    (hDiffEnergy : ppDiffEnergyStatement)
    (hProjectionEnergy : ppProjectionEnergyStatement)
    (hLowEnergy : ppLowEnergyStatement)
    (hChainEnergy : ppChainEnergyStatement)
    (hCauchy : ppCauchyStatement)
    (hRange : ppRangeStatement)
    (hRank : ppRankStatement)
    (hEnlarge : ppEnlargeStatement)
    (hRadiusCost : ppRadiusCostStatement)
    (hSlotCost : ppSlotCostStatement)
    (hXiCost : ppXiCostStatement)
    (hLength : ppLengthStatement)
    (hWeights : ppWeightsStatement)
    (hMomentSquare : ppMomentSquareStatement)
    (hBracket : ppBracketStatement)
    (hCombine : ppCombineStatement)
    (hFloorPower : ppFloorPowerStatement)
    (hInterpolate : ppInterpolateStatement)
    (hSumBound : ppSumBoundStatement)
    (hAbsorb : ppAbsorbStatement)
    (hSplit : ppSplitStatement) :
    PinnedPairingPackageStatement := by
  have ordinary : ppOrdinaryNodeStatement := ppOrdinaryNode_of_forms hHits hAttach hOddForm hReverse
  have mixed : ppCrossNodeStatement := ppCrossNode_of_forms hHits hEvenMask hHalf
  have laws : ppLawsStatement := ppLaws_of_cylinders hCylinder hIntegrals
  have orbit : ppOrbitStatement := ppOrbit_of_mean hMean hTranslate
  have cap : ppBoundMeanStatement := ppBoundMean_of_orbit orbit hCap
  have pairMean : ppPairMeanStatement := ppPairMean_of_orbit orbit hMean
  have decay : ppDecayStatement := ppDecay_of_abs hAbs hHits
  have shift : ppShiftStatement := ppShift_of_projection hProjectionCov
  have gradCov : ppGradCovStatement := ppGradCov_of_projection hProjectionCov
  have actCov : ppActCovStatement := ppActCov_of_slots hForm hMatrixSlots hAction
  have highEnergy : ppHighEnergyStatement := ppHighEnergy_of_projection hDiffEnergy hProjectionEnergy
  have lowEnergy : ppGradEnergyStatement := ppGradEnergy_of_low hDiffEnergy hLow hLowEnergy
  have size : ppOrdinarySizeStatement := ppOrdinarySize_of_energy hForm shift actCov highEnergy hChainEnergy hCauchy
  have crossSize : ppCrossSizeStatement := ppCrossSize_of_energy gradCov lowEnergy highEnergy hCauchy
  have slots : ppNodeSlotsStatement := ppNodeSlots_of_cov hForm shift actCov
  have project : ppProjectOriginStatement := ppProjectOrigin_of_odd hHits hForm shift actCov hOddAction hOddOrigin
  have general : ppOrdinaryReductionStatement := ppOrdinaryReduction_of_projection ordinary project pairMean hForm shift actCov
    slots hSymmetric hTranspose
  have cross : ppCrossReductionStatement := ppCrossReduction_of_halving mixed crossSize pairMean slots hHits gradCov
    hLow hMixedAction
  have trials : ppTrialsStatement := ppTrials_of_reductions general cross size crossSize cap
  have signs : ppSignsStatement := ppSigns_of_square
  have err : ppErrorStatement := ppError_of_bracket hWeights signs hLength hMomentSquare hBracket
  have first : ppFirstBoundStatement := ppFirstBound_of_costs hWeights signs shift hRadiusCost hSlotCost hXiCost err hCombine
  have total : ppSummationStatement := ppSummation_of_interpolation hSlotCost hSeries decay hFloorPower hInterpolate
    hSumBound hAbsorb
  have result : ppTrialBoundStatement := ppTrialBound_of_summation hWeights signs first total hSplit
  exact ppPackage_of_local hGeometry (ppUniform_of_rank hRange hRank)
    (ppLocal_of_trials laws trials hEnlarge result)

end Parisi

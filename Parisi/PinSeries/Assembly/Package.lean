module
public import Parisi.PinSeries.Statements.Package
public import Parisi.PinSeries.Assembly.Basics
public import Parisi.PinSeries.Assembly.Heat
public import Parisi.PinSeries.Assembly.Finite
public import Parisi.PinSeries.Assembly.Comparison
public import Parisi.PinSeries.Assembly.Average
public import Parisi.PinSeries.Assembly.Limit
public import Parisi.PinSeries.Assembly.Expansion
public import Parisi.PinSeries.Assembly.Derivatives
public import Parisi.PinSeries.Assembly.Growth
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem psFinite_of_leaves (analytic : PsHeatLeavesStatement) (model : PsFiniteLeavesStatement)
    (basic : PsBasicsStatement) (heat : HeatStatement) (spin : SpinKernelStatement)
    (pin : PsEPinnedStatement) : PsFiniteComparisonStatement := by
  obtain ⟨pos, raw, logRule, smooth, line, rule, variance, moments, grad, trace, logSize,
    size, dom, gronwall, contract⟩ := analytic
  obtain ⟨base, ratio, prod, read, control, add, zeroSpin, zeroRep, zeroH, cost, ordinary,
    inv, ext⟩ := model
  have hb := psHeatComparison_of_bounds heat pos raw logRule smooth line rule variance
    moments grad trace logSize size dom gronwall contract
  have ht := psReadComparison_of_blocks hb spin basic.2.1 pos base ratio prod read control add
  exact psFiniteComparison_of_returns spin basic ht pin zeroSpin zeroRep zeroH cost ordinary inv ext

theorem psComparison_of_leaves (box : PsBoxLeavesStatement) (limit : PsLimitLeavesStatement)
    (basic : PsBasicsStatement) (finite : PsFiniteComparisonStatement) (aux : AuxKernelStatement)
    (spin : SpinKernelStatement) (torus : TorusProfileStatement) : PsComparisonStatement := by
  obtain ⟨base, profile, row, mask, phys, marks, total, ext, level, project, reorder, join,
    split, weights, cut, prod, avg, pull⟩ := box
  obtain ⟨exhaust, norm, mark, dot, ham, atoms, cond, eval, fatou, mean, pass⟩ := limit
  have hs := psSection_of_rows finite aux base row mask phys marks total ext
  have hb := psBoxComparison_of_sections hs spin basic.2.2.1 level project reorder join split
    weights cut prod avg pull
  have hf := psFull_of_boxes spin aux basic hb exhaust norm mark dot ham atoms cond eval fatou mean pass
  exact psComparison_of_full profile torus basic hf

theorem psLaw_of_series (basic : PsBasicsStatement) (comparison : PsComparisonStatement)
    (series : PsExpansionStatement) (deriv : PsDerivativesStatement) (grow : PsGrowthStatement)
    (bin : PsBinBoundStatement) (score : ExchangeScoreStatement) (torus : TorusProfileStatement) :
    PinSeriesStatement := by
  intro p
  obtain ⟨C, hc, inv, exterior⟩ := comparison p
  obtain ⟨base, decay, upper, drop⟩ := series p C hc inv
  have diff := deriv score torus basic bin p C hc base decay
  refine ⟨C, lt_of_lt_of_le zero_lt_one hc, ?_, grow basic.1 p C hc upper drop decay⟩
  intro d L i B n U hn hu x s hs θ ht
  exact ⟨inv d L i B n U hn hu x s hs θ ht, exterior d L i B n U hn hu x s hs θ ht,
    diff d L i B n U hn hu x s hs θ ht, decay d L i B n U hn hu x s hs θ ht⟩

theorem pinSeriesPackage_of_leaves (base : PsBasicsLeavesStatement) (heat : PsHeatLeavesStatement)
    (finite : PsFiniteLeavesStatement) (box : PsBoxLeavesStatement) (limit : PsLimitLeavesStatement)
    (expansion : PsExpansionLeavesStatement) (derivs : PsDerivativeLeavesStatement)
    (growth : PsGrowthLeavesStatement) : PinSeriesPackageStatement := by
  intro score aux heatLaw _gaussian spin rep _scales torus
  have basic := psBasics_of_laws base.1 base.2.1 base.2.2 rep aux
  have series := psExpansionResults_of_leaves basic aux rep expansion
  have hf := psFinite_of_leaves heat finite basic heatLaw spin series.1
  have cmp := psComparison_of_leaves box limit basic hf aux spin torus
  obtain ⟨first, erase, pair, total, product, tower, dom, sup, cancel, poly, combine, interior,
    endpoint⟩ := derivs
  obtain ⟨bin, upper, order, logTerm, pin, root, polynomial, exponents, prod, square, constants,
    budget⟩ := growth
  exact psLaw_of_series basic cmp series.2
    (psDerivatives_of_steps first erase pair total product tower dom sup cancel poly combine
      interior endpoint)
    (PsGrowth_of_leaves bin upper order logTerm pin root polynomial exponents prod square
      constants budget) bin score torus

end Parisi

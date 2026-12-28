module
public import Parisi.WeightedInterpolation.Assembly.Arc
public import Parisi.WeightedInterpolation.Assembly.Comparison
public import Parisi.WeightedInterpolation.Assembly.Endpoints
public import Parisi.WeightedInterpolation.Assembly.Insertion
public import Parisi.WeightedInterpolation.Assembly.Product
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi.WeightedInterpolation
open Parisi.Contracts

theorem package_of_leaves
    (costBound : CostBoundStatement)
    (costOrder : CostOrderStatement)
    (costRow : CostRowStatement)
    (insertRow : InsertRowStatement)
    (sampleBound : SampleBoundStatement)
    (sampleContinuous : SampleContinuousStatement)
    (arcCalculus : ArcCalculusStatement)
    (speedBound : SpeedBoundStatement)
    (rateReduction : RateReductionStatement)
    (padFactor : PadFactorStatement)
    (marginals : MarginalsStatement)
    (imageTransport : ImageTransportStatement) :
    WeightedInterpolationPackageStatement := by
  intro realize gaussian
  have hreg := regular_of_facts gibbsFacts
  have hcost := gibbsCost_of_bounds gibbsFacts costBound costOrder
  have hins := insertion_of_rows (rawRow_of_product productLaw) costRow insertRow
  have hbud := budgetIntegral_of_field (fieldIntegral_of_gaussian gaussian)
  have hint := productIntegral_of_bounds hbud sampleBound sampleContinuous hcost
  have hprod := productInsertion_of_slices hint hins
  have hc := arcContinuity_of_bounds sampleContinuous sampleBound hbud
  have hd := arcDerivative_of_domination sampleContinuous sampleBound hbud hc
    (sampleDerivative_of_calculus logDerivative arcCalculus) speedBound
  have hrate := rateFormula_of_insertion hd hint hprod rateReduction
  have hcmp := factorComparison_of_rate hc hrate (rateBound_of_order hint hcost)
  have he := endpoints_of_transport hc hreg (factorLaw_of_realization realize)
    marginals imageTransport
  exact weightedInterpolation_of_factors (paddedRealization_of_factors realize padFactor) he hcmp

end Parisi.WeightedInterpolation

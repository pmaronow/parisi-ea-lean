module
public import Parisi.Packages.Interface
public import Parisi.ScheduleBounds.Assembly.Support
public import Parisi.ScheduleBounds.Assembly.Schedule
public import Parisi.ScheduleBounds.Assembly.Iteration
public import Parisi.ScheduleBounds.Assembly.Scalar

public section
namespace Parisi
open Contracts

theorem scheduleBoundsPackage_of_bounds (schedule : sbScheduleStatement)
    (scalar : sbScalarStatement) : ScheduleBoundsPackageStatement := by
  intro scales a ha
  exact ⟨schedule a ha, fun D hD => scalar scales a D ha hD⟩

theorem scheduleBoundsPackage_of_leaves
    (radiusStep : sbRadiusStepStatement)
    (logRadius : sbLogFromRadiusStatement)
    (cost : sbLogCostStatement)
    (counts : sbCountStatement)
    (liftRegime : sbRegimeLiftStatement)
    (upper : sbOrderUpperStatement)
    (power : sbOrderPowerStatement)
    (poly : sbStarPolynomialStatement)
    (pin : sbPinPowerStatement)
    (dim : sbStarDimensionStatement)
    (unroll : sbUnrollStatement)
    (exponent : sbTerminalExponentStatement)
    (errorAbsorb : sbErrorAbsorbStatement)
    (etaUpper : sbEtaUpperStatement)
    (ratioUpper : sbRatioUpperStatement)
    (ceiling : sbCeilingScaleStatement)
    (cancel : sbScaleCancelStatement) : ScheduleBoundsPackageStatement := by
  have trajectory := sbRadiusTrajectory_of_step sbFourLeExpTwo radiusStep
  have support := sbSupport_of_trajectory sbFourLeExpTwo trajectory logRadius cost counts
  have stages := sbStages_of_support support liftRegime
  have logs := sbLogLimit_of_dim sbDimLimit
  have powers := sbLogPowerLimit_of_log logs
  have growth := sbGrowth_of_logPower powers
  have orders := sbOrderProfile_of_bounds logs powers growth upper power
  have stars := sbStarProfile_of_bounds logs powers poly pin dim
  have schedule := sbSchedule_of_profiles orders stars stages
  have iteration := sbIteration_of_unroll unroll sbGeometric
  have terminal := sbTerminalPower_of_exponent exponent
  have remainder := sbRemainder_of_terminal terminal errorAbsorb
  have recurrence := sbRecurrence_of_iteration iteration remainder
  have small := sbSmallExponent_of_growth growth
  have limit := sbEtaLimit_of_upper sbDimLimit small etaUpper
  have factors := sbSmallFactors_of_limit sbDimLimit small ratioUpper limit
  have rate := sbFinalRate_of_ceiling ceiling cancel
  exact scheduleBoundsPackage_of_bounds schedule
    (sbScalar_of_bounds recurrence factors rate sbAbsorb)

end Parisi

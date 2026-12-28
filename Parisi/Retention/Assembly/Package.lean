module
public import Parisi.Retention.Assembly.Growth
public import Parisi.Retention.Assembly.Finite
public import Parisi.Retention.Assembly.Selection
public import Parisi.Retention.Assembly.Measurable
public import Parisi.Retention.Assembly.Integration
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi

theorem retentionPackage_of_leaves
    (rowDefect : retentionRowDefectStatement)
    (rowThin : retentionRowThinStatement)
    (criterion : retentionSizeCriterionStatement)
    (bad : retentionBadSystemsStatement)
    (restrict : retentionRestrictionStatement)
    (meanLe : retentionMeanLeStatement)
    (order : retentionAverageOrderStatement)
    (costAdd : retentionCostAddStatement)
    (testOrder : retentionTestOrderStatement)
    (lawIntegral : retentionLawIntegralStatement)
    (lawMap : retentionLawMapStatement)
    (spin : retentionBoltzmannStatement)
    (energyMeas : retentionEnergyStatement)
    (replicaMeas : retentionReplicasStatement)
    (traceTest : retentionTraceTestStatement)
    (incidentTest : retentionIncidentTestStatement)
    (subsetSum : retentionSubsetSumStatement)
    (bounded : retentionBoundedIntegralStatement)
    (dominated : retentionDominatedStatement)
    (gap : retentionGapBalanceStatement)
    (balance : retentionIntegrateBalanceStatement)
    (remainder : retentionRemainderStatement) :
    Contracts.RetentionPackageStatement := by
  have rowLimit := retentionRowLimit_of_defect rowDefect
  have growth := retentionGrowth_of_bounds rowLimit rowThin criterion
  have exclusion := retentionExclusion_of_growth growth bad
  have setBound := retentionSetBound_of_restriction restrict
  have fixed := retentionFixedBound_of_set restrict meanLe setBound
  have envelope := retentionMeanEnvelope_of_set meanLe setBound order
  have witness := retentionWitness_of_order testOrder
  have selected := retentionSelection_of_witness witness (retentionCostLimit_of_add costAdd)
    retentionCostNonneg restrict fixed
  have pointwise := retentionPointwise_of_exclusion selected exclusion envelope
  have realized := retentionRealized_of_energy energyMeas spin
  have ensemble := retentionEnsemble_of_realized realized lawMap
  have traceMeas := retentionFirst_of_ensemble lawIntegral ensemble replicaMeas traceTest
  have cavity := retentionCavityLaw_of_realized realized
  have site := retentionSiteMeasurable_of_cavity lawIntegral cavity incidentTest
  have meas := retentionMeansMeasurable_of_increment
    (retentionIncrementMeasurable_of_site site traceMeas) subsetSum
  have ints := retentionIntegrable_of_envelope meas envelope bounded
  have integrated := retentionIntegrated_of_pointwise pointwise ints envelope dominated
  have pressureEq := retentionPressureBalance_of_gap ints gap balance
  exact retention_of_squeeze ints
    (retentionSqueeze_of_pressure ints integrated pressureEq rowLimit remainder)

end Parisi

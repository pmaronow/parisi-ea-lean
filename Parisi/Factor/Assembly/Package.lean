module
public import Parisi.Factor.Assembly.Field
public import Parisi.Factor.Assembly.Comparison
public import Parisi.Factor.Assembly.Width
public import Parisi.Factor.Assembly.Law
public import Parisi.Factor.Assembly.Observables
public import Parisi.Factor.Assembly.Transfer
public import Parisi.Factor.Assembly.Covariance
public import Parisi.Factor.Assembly.Estimate
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem factorPackage_of_uniform (compare : faCompareStatement) (bound : faUniformStatement) :
    FactorPackageStatement := by
  intro gaussian gauge maxima replicas p C n L M hn hL hM
  obtain ⟨D, hD, cmp⟩ := compare maxima
  exact ⟨1 + 2 * faCost D n (faScale p C M) L,
    bound D hD cmp gaussian gauge replicas p C n L M hn hL hM⟩

theorem factorPackage_of_leaves
    (fieldGauge : faFieldGaugeStatement)
    (fiber : faFiberStatement)
    (incidence : faIncidenceStatement)
    (rowEnergy : faRowEnergyStatement)
    (energySum : faEnergySumStatement)
    (fieldSum : faFieldSumStatement)
    (blockScale : faBlockScaleStatement)
    (metric : faMetricStatement)
    (heightSq : faHeightSqStatement)
    (dot : faDotStatement)
    (slice : faRowSliceStatement)
    (transpose : faTransposeStatement)
    (signMax : faSignMaxStatement)
    (normal : faNormalSqStatement)
    (absMoment : faAbsMomentStatement)
    (rms : faRmsStatement)
    (rows : faIntegrateRowsStatement)
    (mass : faMassStatement)
    (realized : faRealizedMeasStatement)
    (kernel : faKernelStatement)
    (xMeas : faXMeasStatement)
    (first : faFirstSpinStatement)
    (test : faBoundedTestStatement)
    (indicators : faIndicatorsStatement)
    (eval : faEvaluateStatement)
    (uMeas : faUMeasStatement)
    (finiteValue : faFiniteValueStatement)
    (meanMeas : faReplicaMeanMeasStatement)
    (average : faAverageStatement)
    (lip : faL1LipStatement)
    (fieldMeas : faFieldMeasStatement)
    (localBound : faLocalBoundStatement)
    (marginal : faMarginalL1Statement)
    (product : faProductStatement)
    (fixed : faFixedFieldStatement)
    (fubini : faFubiniStatement)
    (project : faProjectCovStatement)
    (center : faCenteringStatement)
    (signed : faSignedSumStatement)
    (linCenter : faLinCenterStatement)
    (dominate : faDominateStatement)
    (normalize : faNormalizeStatement) : FactorPackageStatement := by
  have vec := faVector_of_energy fiber incidence rowEnergy energySum fieldSum blockScale
  have scaled := faScaledMetric_of_height metric heightSq
  have inc := faIncrement_of_metric scaled dot
  have cmp := faCompare_of_increments (faScoreLip_of_dot dot) inc
  have path := faPathMax_of_transpose slice transpose signMax
  have moment := faRowMoment_of_square slice normal absMoment
  have width := faWidth_of_rows path moment rms rows
  have law := faLaw_of_gauge mass realized kernel xMeas first test indicators
  have spin := faSpinData_of_average eval uMeas finiteValue meanMeas average
  have field := faFieldData_of_growth lip fieldMeas (faGrowth_of_bound lip localBound) marginal
  have eqn := faTermEq_of_gauge fieldGauge
  have transfer := faTransfer_of_fubini (faTermL1_of_product eqn product fixed) fubini
  have proj := faProjection_of_transfer eqn project
  have cov := faCovMax_of_path center signed (faPathBound_of_center eval linCenter) dominate
  have parts := faComponent_of_real proj vec (faRealBound_of_width cov width)
  exact factorPackage_of_uniform cmp
    (faUniform_of_components law spin field transfer parts normalize)

end Parisi

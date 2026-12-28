module
public import Parisi.Packages.Interface
public import Parisi.Stability.Assembly.Probe
public import Parisi.Stability.Assembly.Segment
public import Parisi.Stability.Assembly.Comparison
public import Parisi.Stability.Assembly.Moment
public import Parisi.Stability.Assembly.Limit
public import Parisi.Stability.Assembly.Transfer

public section
namespace Parisi
open Local Contracts

theorem stabilityPackage_of_parts
    (compare : stabilityComparisonStatement) (fields : stabilityAllFieldsStatement)
    (inc : stabilityIncrementStatement) : StabilityPackageStatement := by
  intro sens profile cavity recu typical lower classification weak p C C' D K' h d e close
  obtain ⟨B, d', e', center, identity, corr⟩ :=
    compare sens profile cavity p C C' D K' h d e close
  exact inc p D (changed D K' h)
    (fields sens profile recu typical lower classification weak p B D (changed D K' h)
      d' e' center identity) corr

theorem stabilityPackage_of_leaves
    (meanD : stabilityMeanDerivativeStatement)
    (meanS : stabilityMeanSlopeStatement)
    (data : stabilityProbeDataStatement)
    (prod : stabilityProbeProductsStatement)
    (sqInt : stabilitySquareIntegralStatement)
    (density : stabilityDensityFloorStatement)
    (transfer : stabilityDensityComparisonStatement)
    (cs : stabilityIntervalSquareStatement)
    (sqLim : stabilitySquareSqueezeStatement)
    (cost : stabilityCostLimitsStatement)
    (meas : stabilityPairMeasurableStatement)
    (integr : stabilityPairIntegrableStatement)
    (row : stabilityRowEntryStatement)
    (coord : stabilityCoordinateStatement)
    (box : stabilityEncloseStatement)
    (marg : stabilityMarginalStatement)
    (mom : stabilityMomentRegularStatement)
    (phiInt : stabilityPhiIntegrableStatement)
    (residual : stabilityTailIntegralStatement)
    (tailLim : stabilityTailSqueezeStatement)
    (pointwise : stabilityPointwiseStatement) : StabilityPackageStatement := by
  have bar := stabilityBarField_of_parts stabilitySiteField_of_evaluation
    (stabilityMeanField_of_parts meanD meanS)
  have square := stabilitySquare_of_parts bar (stabilitySquareBound_of_parts data prod sqInt)
  have segment := stabilitySegment_of_parts density transfer cs
  have osc := stabilityOscillation_of_ordered (stabilityOrderedOscillation_of_parts segment sqLim)
  have compare := stabilityComparison_of_parts (stabilityCentered_of_parts cost square osc)
    (stabilityIdentity_of_cost cost) (stabilityCorrection_of_cost cost)
  have finite := stabilityFullEntry_of_parts coord row meas integr
  have limit := stabilityEnclosedEntry_of_parts box marg mom
  have entry := stabilityEntryLimit_of_parts coord finite limit
  have cluster := stabilityCluster_of_parts pointwise (stabilityComplementLimit_of_entry entry)
  have tail := stabilityTail_of_parts (stabilityIntegratedTail_of_parts phiInt mom residual) tailLim
  have identify := stabilityIdentify_of_parts stabilityConstant_of_centered
    stabilityMomentEq_of_complement (stabilityTailIdentify_of_tail tail)
  have extract := stabilityExtract_of_parts stabilityRegularComp_of_tendsto
    stabilityMixtureComp_of_tendsto
  have fields := stabilityAllFields_of_parts stabilityRegularComp_of_tendsto extract cluster
    (stabilityClusterField_of_identify identify)
  exact stabilityPackage_of_parts compare fields stabilityIncrement_of_comparisons

end Parisi

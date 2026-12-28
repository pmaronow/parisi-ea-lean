module
public import Parisi.Support.Assembly.Recurrence
public import Parisi.Support.Assembly.Atom
public import Parisi.Support.Assembly.Basis
public import Parisi.Packages.Interface

public section
namespace Parisi
open Parisi.Contracts

theorem supportPackage_of_singleTest (ht : SupportSingleTestStatement)
    (hb : SupportBasisStatement) : SupportPackageStatement := by
  intro hweak _ ν Λ Q hc hq
  exact hb ν Q (ht (hweak.1 Signed).1 ν Λ Q hc hq)

theorem supportPackage_of_leaves
    (hchange : SupportBlockChangeStatement)
    (hproduct : SupportPivotProductStatement)
    (hmarginal : SupportMarginalStatement)
    (hpower : SupportPairPowerStatement)
    (hregular : SupportPairsRegularStatement)
    (heval : SupportEvalBoundsStatement)
    (hsandwich : SupportSandwichStatement)
    (hstep : SupportHarmonicStepStatement)
    (htelescope : SupportTelescopeStatement)
    (hneighborhood : SupportNeighborhoodStatement)
    (hinterval : SupportIntervalTestStatement) :
    Parisi.Contracts.SupportPackageStatement := by
  have hm := supportMean_of_marginal hmarginal
  have hpivot := supportPivotIdentity_of_change hchange hproduct hmarginal
  have hr := supportRecurrence_of_pivot hpivot (supportPairStep_of_regular hregular)
    hpower supportOldSum
  have hzero := supportScalarZero_of_harmonic hstep htelescope supportHarmonicLimit
  have hpos := supportPositive_of_scalar
    (supportAtomBounds_of_sandwich supportUnitIntegrable hsandwich) hzero
  have ht := supportSingleTest_of_recurrence heval supportUnitIntegrable hm hr hpos
  have hb := supportBasis_of_intervals (supportIntervalMass_of_test hinterval heval)
    (supportFromIntervals_of_neighborhood hneighborhood)
  exact supportPackage_of_singleTest ht hb

end Parisi

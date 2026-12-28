module
public import Parisi.AtomicApproximation.Assembly.Grids
public import Parisi.AtomicApproximation.Assembly.Rounding
public import Parisi.Packages.Interface

public section
namespace Parisi.AtomicApproximation
open Contracts

theorem atomicApproximation_of_parts (dense : DensityStatement)
    (grids : GridExistenceStatement) (valid : GridLevelsStatement) :
    AtomicApproximationStatement :=
  ⟨dense, grids, valid⟩

theorem package_of_leaves (keep : PositiveCarrierStatement) (sort : OrderedCarrierStatement)
    (gap : CdfGapStatement) (top : TopMassStatement) (grid : TrialGridStatement)
    (finite : TrialFiniteStatement) (tests : TrialTestsStatement) :
    AtomicApproximationPackageStatement := by
  intro weak
  exact atomicApproximation_of_parts
    (density_of_rounded (roundedApproximation_of_trials grid finite tests weak))
    (gridExistence_of_carriers keep sort)
    (gridLevels_of_cdf (fullCdf_of_gap_top gap top))

end Parisi.AtomicApproximation

module
public import Parisi.Packages.Interface
public import Parisi.Susceptibility.Assembly.Estimates
public import Parisi.Susceptibility.Assembly.Cube
public import Parisi.Susceptibility.Assembly.Lattice
public import Parisi.Susceptibility.Assembly.Torus

@[expose] public section
namespace Parisi
open Contracts

theorem susceptibilityPackage_of_density_lattice (hdensity : chiDensityStatement)
    (hlattice : chiLatticeStatement) : SusceptibilityPackageStatement := by
  intro hg hs hc p a ha
  exact ⟨hdensity hg hs hc p a ha, hlattice hg hs p a ha⟩

theorem susceptibilityPackage_of_leaves
    (hgrowth : chiPowerBudgetStatement) (hcount : chiScaledCountStatement)
    (hfinite : chiFiniteFloorStatement) (hcenter : chiCenterStatement)
    (hexception : chiExceptionStatement) (hcard : chiCubeCardStatement)
    (hdist : chiCubeDistanceStatement) (hnear : chiNearStatement)
    (hsize : chiTorusSizeStatement) : SusceptibilityPackageStatement := by
  have hcube := chiCubeRange_of_bounds hcard (chiCubeLower_of_card hcard) hdist hnear
  have hmass := chiCubeMass_of_range_growth hcube hgrowth (chiScaledMass_of_count hcount)
  have hfloor := chiLatticeFloor_of_series (chiSeriesFloor_of_finite hfinite)
  have hbudget := chiTorusBudget_of_size_growth hsize hgrowth
  have hmean := chiMean_of_center_exception hcenter hexception
  exact susceptibilityPackage_of_density_lattice
    (chiDensity_of_range_budget_mean (chiTorusRange_of_near hnear) hbudget
      chiTorusOrigin_of_correlation hmean)
    (chiLattice_of_mass_floor hmass hfloor)

end Parisi

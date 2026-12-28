module
public import Parisi.Coherence.Assembly.Transport
public import Parisi.Coherence.Assembly.Bounds
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem coherencePackage_of_leaves
    (ht : CoherenceFirstTableStatement)
    (hk : CoherenceKernelIntegralStatement)
    (hs : CoherenceShiftStatement)
    (hl : CoherenceLengthStatement) :
    CoherencePackageStatement := by
  intro hgrad hspec haux hprofile hrep hgeom _hscales
  have hi := coherenceFirstIntegral_of_table ht hk hrep
  have ho := coherenceOriginal_of_integral hi haux
  have hsite := coherenceAtSite_of_original ho coherencePrefix coherenceWindow hprofile
  have hstat := coherenceStationary_of_shift hs coherencePrefix haux hgeom
  have hmove := coherenceTransport_of_site_mean hsite (coherenceMean_of_stationary hstat)
  exact coherence_of_displacement hl (coherenceBeforeDecay_of_transport hmove hspec)
    (coherenceDisplacement_of_gradient hl hgrad)

end Parisi

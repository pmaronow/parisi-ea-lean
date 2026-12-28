module

public import Parisi.Concavity.Assembly.Model
public import Parisi.Concavity.Assembly.Calculus
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem concavityPackage_of_leaves
    (hf : CcFeaturesStatement) (hp : CcPressureAdapterStatement)
    (hr : CcReplicaSquareStatement) (hb : CcMomentBoundStatement)
    (hc : CcConcaveAdapterStatement) (hq : CcContinuousAdapterStatement)
    (hv : CcPathStatement) (hs : CcRateAdapterStatement)
    (ha : CcAffineAdapterStatement) (hl : CcLineStatement) :
    ConcavityPackageStatement := by
  have hm := ccModel_of_leaves hf hp hr hb
  exact fun _ _ _ _ => concavity_of_model hm hc hq hv hs ha hl

end Parisi

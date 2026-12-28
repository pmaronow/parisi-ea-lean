module
public import Parisi.CorrelationAlgebra.Assembly.Finite
public import Parisi.CorrelationAlgebra.Assembly.Expectations
public import Parisi.CorrelationAlgebra.Assembly.Bounds
public import Parisi.Packages.Interface

public section
namespace Parisi
open Parisi.Contracts

theorem correlationAlgebraPackage_of_leaves
    (hsame : corrAlgSameWindowStatement)
    (hshare : corrAlgShareWindowStatement)
    (hsep : corrAlgSeparateWindowStatement)
    (hconn : corrAlgConnectedWindowStatement)
    (hswap : corrAlgSwapStatement)
    (hpol : corrAlgPolarizeStatement)
    (hr : corrAlgRestrictionStatement)
    (ht : corrAlgReplicaTestStatement)
    (hp : corrAlgPolynomialStatement)
    (hcs : corrAlgCovarianceStatement)
    (hv : corrAlgSpinVarianceStatement) :
    CorrelationAlgebraPackageStatement := by
  intro hrepl
  have hm := corrAlgFiniteMoments_of_windows hsame hshare hsep hswap hpol
  have hc := corrAlgFiniteConnected_of_window hconn hswap hpol
  have hf := corrAlgFixed_of_table_lift (corrAlgTable_of_restriction hr)
    (corrAlgLift_of_replicas hrepl) hm hc
  have ha := corrAlgAveraged_of_fixed hf (corrAlgIntegrable_of_fixed hf ht hp)
  exact corrAlg_of_averaged_bound ha (corrAlgBound_of_unit (corrAlgUnit_of_covariance hcs hv))

end Parisi

module
public import Parisi.PoissonArrival.Assembly.Transport
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi.PoissonArrival

theorem package_of_leaves (cells : CellProductStatement) (push : LabeledPushStatement)
    (occupied : OccupiedIntegralStatement) (scalar : ExpMinusStatement)
    (realTest : RealLaplaceStatement) : Contracts.PoissonArrivalPackageStatement := by
  intro _replicas
  have law := countingLaw_of_cells componentIdentity cells push
  exact poissonArrival_of_transport (cloudTransport_of_countingLaw law occupied)
    scalar (measureLaplace_of_real scalar realTest)

end Parisi.PoissonArrival

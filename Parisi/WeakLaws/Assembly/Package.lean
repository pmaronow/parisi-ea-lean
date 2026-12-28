module
public import Parisi.WeakLaws.Assembly.Topology
public import Parisi.WeakLaws.Assembly.Density
public import Parisi.WeakLaws.Assembly.Blocks
public import Parisi.WeakLaws.Assembly.Moments
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem weakLaws_of_topology_blocks_moments (ht : wlTopologyStatement)
    (hb : wlBlocksStatement) (hm : wlMomentsStatement) : WeakLawsStatement :=
  ⟨ht.1, hb, hm, ht.2.1, ht.2.2.1, ht.2.2.2⟩

theorem weakLawsPackage_of_leaves (hb : wlLawBorelStatement) (ho : wlOpenMassStatement)
    (hr : wlRetractStatement) (ha : wlApproxStatement) (hs : wlSpanStatement)
    (hi : wlIntegralDistStatement) (ht : wlTransferStatement) (hl : wlBlockLiftStatement)
    (hc : wlBlockCoordinateStatement) (hm : wlMomentMulStatement)
    (he : wlMomentSeparateStatement) : WeakLawsPackageStatement :=
  let hw := wlTopology_of_parts hb ho hr
  let hd := wlDensity_of_parts ha hs hi ht
  weakLaws_of_topology_blocks_moments hw (wlBlocks_of_parts hd hl hc)
    (wlMoments_of_parts hw.1 hd hm he)

end Parisi

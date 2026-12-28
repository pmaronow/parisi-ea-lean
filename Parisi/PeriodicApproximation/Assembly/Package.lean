module

public import Parisi.PeriodicApproximation.Assembly.Windows
public import Parisi.PeriodicApproximation.Assembly.Pairs
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem periodicApproximationPackage_of_transfers (hw : PaWindowsStatement)
    (hp : PaPairsStatement) : PeriodicApproximationPackageStatement :=
  fun hg hs hl hr => ⟨hw hg hs hl hr, hp hg hs hl⟩

theorem periodicApproximationPackage_of_leaves (hi : PaWindowImageStatement)
    (hm : PaReplicaMapStatement) (ht : PaWindowIntegralStatement)
    (ha : PaImageSizesStatement) (hl : PaMarginalStatement) (hs : PaStateIntegralStatement)
    (hb : PaTupleTestStatement) (hr : PaSampleLawStatement) (hc : PaCylinderContinuousStatement)
    (ho : PaSpinCylindersStatement) (hp : PaSpinPullbackStatement) (hn : PaNearStatement) :
    PeriodicApproximationPackageStatement :=
  periodicApproximationPackage_of_transfers
    (paWindows_of_leaves hi hm ht ha hl hs hb)
    (paPairs_of_leaves hm hl hs hr hc ho hp hn)

end Parisi

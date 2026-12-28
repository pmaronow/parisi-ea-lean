module
public import Parisi.NeighborPair.Assembly.Counting
public import Parisi.NeighborPair.Assembly.Transport
public import Parisi.NeighborPair.Assembly.Averages
public import Parisi.Packages.Interface

public section
open Filter
namespace Parisi
open Contracts Main

theorem npComparison_of_averages (hm : npProductMeanStatement)
    (hs : npTwoSwapStatement) (hb : npMixedBoundStatement)
    (hw : npWindowAverageStatement) (hG : GeometryStatement) : NeighborPairStatement := by
  intro p
  obtain ⟨C, hC, h⟩ := hs p
  have hp : 0 < 2 * C + 3 := add_pos (mul_pos zero_lt_two hC) zero_lt_three
  refine ⟨2 * C + 3, hp, h.mono ?_⟩
  intro d hd L x z hxz c
  have hN := ((hG d).2.2 L).2.2.2.1
  have hu := fun a b => (hb d L (finite p d L) a b c).2
  rw [(hw p d L x z c).2]
  refine hm _ x z (neighbors x).val (neighbors z).val d.val
    (mixed (finite p d L) x z c) (fun w => mixed (finite p d L) w.1 w.2 c)
    C d.property (hN x).1 (hN z).1 hC (hd L x z hxz c) ?_
  intro w _
  exact (abs_sub _ _).trans ((add_le_add (hu x z) (hu w.1 w.2)).trans_eq one_add_one_eq_two)

theorem neighborPairPackage_of_leaves
    (hc : npCollisionCountStatement) (hd : npMeanDeviationStatement)
    (hs : npExceptionalSumStatement) (hr : npRateStatement)
    (he : npPairEligibleStatement) (hg : npGoodMoveStatement)
    (hf : npPairMeasurableStatement) (hb : npProbabilityBoundStatement)
    (hk : npKernelMeasurableStatement) (hi : npMeanInterchangeStatement) :
    NeighborPairPackageStatement := by
  intro hswap hgeom _hprofile hrep
  have hmean := npProductMean_of_fraction (npCollisionFraction_of_count hc)
    (npExceptionalMean_of_sum hd hs) hr
  have htwo := npTwoSwap_of_move hg (npSwapPair_of_tests he hswap) hgeom
  have hmix := npMixedBound_of_nested (npNested_of_probability hb hk) hf he hrep
  have hwindow := npWindowAverage_of_product (npWindowProduct_of_replicas hrep) hi hmix
  exact npComparison_of_averages hmean htwo hmix hwindow hgeom

end Parisi

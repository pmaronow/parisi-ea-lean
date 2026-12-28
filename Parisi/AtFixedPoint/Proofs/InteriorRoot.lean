module
public import Parisi.AtFixedPoint.Statements.Root
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.REMP.Assembly
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.REMP001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.REMP002.Main

namespace Parisi.AtFixedPoint.Proofs

public theorem InteriorRoot : Parisi.AtFixedPoint.InteriorRootAdapterStatement := by
  unfold Parisi.AtFixedPoint.InteriorRootAdapterStatement
  intro hField p
  obtain ⟨r, ⟨hr, he⟩, hu⟩ :=
    SpinGlass.BP.REMP.replicaSymmetricFixedPoint SpinGlass.W.REMP001.main
      SpinGlass.W.REMP002.main p.t p.γ p.ht p.hγ
  let q : UnitQ := ⟨r, Set.Ioo_subset_Icc_self hr⟩
  have hq : IsFixed p q := ⟨hr, he.trans (hField p q).2.2⟩
  refine ⟨q, hq, fun s hs => Subtype.ext ?_⟩
  exact hu s.val ⟨hs.1, hs.2.trans (hField p s).2.2.symm⟩

end Parisi.AtFixedPoint.Proofs

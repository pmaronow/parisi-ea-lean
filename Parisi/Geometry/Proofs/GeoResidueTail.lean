module
public import Parisi.Geometry.Statements.Embedding
public import Parisi.Vendor.Spin.SpinGlassOrder.Truncation

namespace Parisi.Geometry.Proofs

public theorem GeoResidueTail : Parisi.GeoResidueTailStatement := by
  unfold Parisi.GeoResidueTailStatement
  intro d A
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (SpinGlass.eventually_residue_injective (d := d.val) A)
  exact Filter.eventually_atTop.mpr ⟨N, fun k hk => hN (k + 1) (Nat.le_succ_of_le hk)⟩

end Parisi.Geometry.Proofs

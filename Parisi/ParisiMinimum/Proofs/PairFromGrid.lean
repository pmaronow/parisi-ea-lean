module
public import Parisi.ParisiMinimum.Statements.Minimum
public import Parisi.Vendor.Scalar.SpinGlassOrder.Close.ADAPT

namespace Parisi.ParisiMinimum.Proofs

public theorem PairFromGrid : Parisi.ParisiMinimum.PairFromGridStatement := by
  intro p hg
  obtain ⟨F, μ, hpair⟩ :=
    SpinGlass.parisiPair_of_grid hg SpinGlass.Close.ADAPT.closed.1 p.ht p.hγ.le
  exact ⟨F, μ, hpair⟩

end Parisi.ParisiMinimum.Proofs

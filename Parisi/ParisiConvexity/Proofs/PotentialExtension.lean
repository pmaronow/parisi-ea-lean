module
public import Parisi.ParisiConvexity.Statements.Potential
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.CHEN001.Main

namespace Parisi.ParisiConvexity.Proofs

public theorem PotentialExtension : Parisi.ParisiConvexity.PotentialExtensionStatement := by
  intro p
  exact SpinGlass.W.CHEN001.potential_fixedFieldGridExtension p.t p.ht

end Parisi.ParisiConvexity.Proofs

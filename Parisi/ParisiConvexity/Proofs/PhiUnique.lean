module
public import Parisi.ParisiConvexity.Statements.Bridge
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarTrialDensity
public import Parisi.ParisiMinimum.Proofs.GridExtension

namespace Parisi.ParisiConvexity.Proofs

public theorem PhiUnique : Parisi.ParisiConvexity.PhiUniqueStatement := by
  intro hrec p U hU
  exact SpinGlass.fixedFieldGridExtension_unique
    (Parisi.ParisiMinimum.Proofs.GridExtension hrec p) hU

end Parisi.ParisiConvexity.Proofs

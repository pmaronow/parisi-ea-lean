module
public import Parisi.WeakLaws.Statements.Topology
public import Parisi.Vendor.Inventory.WeakBorel

namespace Parisi.WeakLaws.Proofs

public theorem wlLawBorel : Parisi.wlLawBorelStatement := by
  intro X _ _ _ _ _
  exact Parisi.Inventory.compactLawBorel (X := X)

end Parisi.WeakLaws.Proofs

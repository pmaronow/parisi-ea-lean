module
public import Parisi.Replicas.Statements.Powers
public import Parisi.Vendor.DS.OverlapPaper.DSFiniteIIDWeak

namespace Parisi.Replicas.Proofs

public theorem RepPower : Parisi.RepPowerStatement := by
  intro V _ n
  exact OverlapPaper.continuous_finiteIIDProbability (E := Parisi.Spin V) n

end Parisi.Replicas.Proofs

module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

public theorem LCOddDelta : Parisi.LCOddDeltaStatement := by
  unfold Parisi.LCOddDeltaStatement
  intro d L a r b U h σ y
  simp only [Parisi.LCOddPart, Parisi.LCOddValue]
  rw [h]
  ring

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddDelta : Parisi.LCOddDeltaStatement :=
  Parisi.LocalChain.Proofs.LCOddDelta

module
public import Parisi.PinnedPairing.Statements.Expectations

namespace Parisi.PinnedPairing.Proofs

public theorem ppTranslate : Parisi.ppTranslateStatement := by
  intro d L p i n U hA hG hU x

  have hPerm := hA.2.2.2.2.2.2.2

  have hDist := hG.2.2.2.1
  have key := hPerm i ∅ n U hU (Equiv.addLeft x) (fun a b => hDist x a b)
  rw [Finset.image_empty] at key
  exact key

end Parisi.PinnedPairing.Proofs

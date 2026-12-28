module
public import Parisi.PinProducts.Statements.Orders

namespace Parisi.PinProducts.Proofs

public theorem PPReorder : Parisi.PPReorderStatement := by
  intro p i d L B last k j S D hSame
  obtain ⟨e, he⟩ := hSame
  have hjk : j = k := by
    simpa using Fintype.card_congr e
  refine ⟨hjk, ?_⟩
  funext env
  unfold Parisi.PP.blockTerm
  congr 1
  apply Fintype.prod_equiv e
  intro l
  simp only [he l]

end Parisi.PinProducts.Proofs

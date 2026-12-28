module
public import Parisi.NeighborPair.Statements.Transport

namespace Parisi.NeighborPair.Proofs

public theorem npGoodMove : Parisi.npGoodMoveStatement := by
  unfold Parisi.npGoodMoveStatement
  intro V _ x z A B w M r hxz hw hbad hA hB
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hw
  have hz : w.1 ≠ z := fun h => hbad (Finset.mem_filter.mpr ⟨hw, Or.inl h⟩)
  have hd : w.1 ≠ w.2 := fun h => hbad (Finset.mem_filter.mpr ⟨hw, Or.inr (Or.inr h)⟩)

  have e1 := hA w.1 h1 x z
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hz.symm] at e1

  have e2 := hB w.2 h2 w.1 z
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz hd] at e2
  exact le_trans (abs_sub_le (M x z) (M w.1 z) (M w.1 w.2)) (add_le_add e1 e2)

end Parisi.NeighborPair.Proofs

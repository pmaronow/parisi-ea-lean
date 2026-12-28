module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private theorem card_insert_union_le {β : Type*} [DecidableEq β] (a : β) (A B : Finset β) :
    (insert a (A ∪ B)).card ≤ A.card + B.card + 1 := by
  have h1 := Finset.card_insert_le a (A ∪ B)
  have h2 := Finset.card_union_le A B
  omega

private theorem card_filter_image_le {β : Type*} [DecidableEq β] {m : ℕ} (j : Fin m)
    (g : Fin m → β) :
    ((Finset.univ.filter fun l : Fin m => j < l).image g).card ≤ m := by
  calc ((Finset.univ.filter fun l : Fin m => j < l).image g).card
      ≤ (Finset.univ.filter fun l : Fin m => j < l).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp

public theorem sgStarSize : Parisi.sgStarSizeStatement := by
  intro d L m W q j
  unfold Parisi.sgStar
  refine (card_insert_union_le _ _ _).trans ?_
  exact Nat.add_le_add_right
    (Nat.add_le_add Finset.card_image_le (card_filter_image_le _ _)) 1

end Parisi.StarGeometry.Proofs

module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

private theorem tayC_subset_union {d : Dim} {L : Side}
    (B : Finset (Torus d L)) (b s : Torus d L) :
    Parisi.tayCOffsets B b s ⊆
      B.image (fun z => z - b) ∪ B.image (fun z => z - (b + s)) := by
  intro h hh
  rw [Parisi.tayCOffsets, Finset.mem_filter] at hh
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases hh.2 with h1 | h1
  · exact Or.inl ⟨h + b, h1, add_sub_cancel_right h b⟩
  · exact Or.inr ⟨h + b + s, h1, by rw [add_assoc, add_sub_cancel_right]⟩

public theorem TayCCard : Parisi.TayCCardStatement := by
  unfold Parisi.TayCCardStatement
  intro d L B b s
  calc (Parisi.tayCOffsets B b s).card
      ≤ (B.image (fun z => z - b) ∪ B.image (fun z => z - (b + s))).card :=
        Finset.card_le_card (tayC_subset_union B b s)
    _ ≤ (B.image (fun z => z - b)).card + (B.image (fun z => z - (b + s))).card :=
        Finset.card_union_le _ _
    _ ≤ B.card + B.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * B.card := (two_mul _).symm

end Parisi.TaylorExpansion.Proofs

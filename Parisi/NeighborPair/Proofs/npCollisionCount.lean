module
public import Parisi.NeighborPair.Statements.Counting

namespace Parisi.NeighborPair.Proofs

open Finset

private lemma npBad_subset_cover {V : Type} [DecidableEq V] (x z : V) (A B : Finset V) :
    Parisi.npBad x z A B ⊆ ((({z} : Finset V) ×ˢ B) ∪ (A ×ˢ {x})) ∪ A.diag := by
  intro w hw
  unfold Parisi.npBad at hw
  rw [Finset.mem_filter, Finset.mem_product] at hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_product, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_singleton, Finset.mem_diag]
  rcases h3 with h3 | h3 | h3
  · exact Or.inl (Or.inl ⟨h3, h2⟩)
  · exact Or.inl (Or.inr ⟨h1, h3⟩)
  · exact Or.inr ⟨h1, h3⟩

private lemma npBad_card_le {V : Type} [DecidableEq V] (x z : V) (A B : Finset V) (n : ℕ)
    (hA : A.card = n) (hB : B.card = n) :
    (Parisi.npBad x z A B).card ≤ 3 * n := by
  have h1 := Finset.card_le_card (npBad_subset_cover x z A B)
  have h2 := Finset.card_union_le ((({z} : Finset V) ×ˢ B) ∪ (A ×ˢ {x})) A.diag
  have h3 := Finset.card_union_le (({z} : Finset V) ×ˢ B) (A ×ˢ {x})
  have h4 : (({z} : Finset V) ×ˢ B).card = n := by
    rw [Finset.card_product, Finset.card_singleton, one_mul, hB]
  have h5 : (A ×ˢ ({x} : Finset V)).card = n := by
    rw [Finset.card_product, Finset.card_singleton, mul_one, hA]
  have h6 : A.diag.card = n := by
    rw [Finset.diag_card, hA]
  omega

public theorem npCollisionCount : Parisi.npCollisionCountStatement := by
  intro V _ x z A B n hA hB
  exact npBad_card_le x z A B n hA hB

end Parisi.NeighborPair.Proofs

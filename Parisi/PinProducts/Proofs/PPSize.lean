module
public import Parisi.PinProducts.Statements.Orders

namespace Parisi.PinProducts.Proofs

open scoped Classical

variable {d : Dim} {L : Side}

private lemma total_subset_of_blocks {B : Finset (Torus d L)} {k : ℕ}
    {S T : Fin k → Finset (Torus d L)} (h : Parisi.Spatial.Blocks B S T) :
    Parisi.PP.total S ⊆ B := by
  intro x hx
  unfold Parisi.PP.total at hx
  obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
  exact (h.1 j).1 hxj

private lemma card_total_eq_sum {B : Finset (Torus d L)} {k : ℕ}
    {S T : Fin k → Finset (Torus d L)} (h : Parisi.Spatial.Blocks B S T) :
    (Parisi.PP.total S).card = ∑ j, (S j).card := by
  unfold Parisi.PP.total
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact (h.2 i j hij).1

private lemma one_le_card_block {B : Finset (Torus d L)} {k : ℕ}
    {S T : Fin k → Finset (Torus d L)} (h : Parisi.Spatial.Blocks B S T) (j : Fin k) :
    1 ≤ (S j).card :=
  Finset.card_pos.mpr (h.1 j).2.1.1

private lemma injective_of_blocks {B : Finset (Torus d L)} {k : ℕ}
    {S T : Fin k → Finset (Torus d L)} (h : Parisi.Spatial.Blocks B S T) :
    Function.Injective S := by
  intro i j hSij
  by_contra hne
  have hd : Disjoint (S i) (S j) := (h.2 i j hne).1
  obtain ⟨x, hx⟩ := (h.1 i).2.1.1
  have hxj : x ∈ S j := hSij ▸ hx
  exact Finset.disjoint_left.mp hd hx hxj

public theorem PPSize : Parisi.PPSizeStatement := by
  intro d L B k S T h
  refine ⟨total_subset_of_blocks h, ?_, injective_of_blocks h⟩
  calc k = ∑ _j : Fin k, 1 := by simp
    _ ≤ ∑ j, (S j).card := Finset.sum_le_sum fun j _ => one_le_card_block h j
    _ = (Parisi.PP.total S).card := (card_total_eq_sum h).symm

end Parisi.PinProducts.Proofs

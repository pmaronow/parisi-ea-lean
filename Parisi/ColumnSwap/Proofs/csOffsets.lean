module
public import Parisi.ColumnSwap.Statements.Schur

namespace Parisi.ColumnSwap.Proofs

open Parisi.ColumnSwap

private theorem offsets_card_le {d : Dim} {L : Side} (b s : Torus d L)
    (Z : Finset (Torus d L)) :
    (offsets b s Z).card ≤ 2 * Z.card := by
  unfold offsets
  calc ((Z.image fun z => z - b) ∪ (Z.image fun z => z - s - b)).card
      ≤ (Z.image fun z => z - b).card + (Z.image fun z => z - s - b).card :=
        Finset.card_union_le _ _
    _ ≤ Z.card + Z.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * Z.card := by omega

private theorem mem_offsets_iff {d : Dim} {L : Side} (b s h : Torus d L)
    (Z : Finset (Torus d L)) :
    h ∈ offsets b s Z ↔ h + b ∈ Z ∨ h + b + s ∈ Z := by
  simp only [offsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨z, hz, hzh⟩ | ⟨z, hz, hzh⟩)
    · left
      have e : h + b = z := by rw [← hzh]; abel
      rw [e]
      exact hz
    · right
      have e : h + b + s = z := by rw [← hzh]; abel
      rw [e]
      exact hz
  · rintro (h1 | h2)
    · exact Or.inl ⟨h + b, h1, by abel⟩
    · exact Or.inr ⟨h + b + s, h2, by abel⟩

public theorem csOffsets : Parisi.csOffsetsStatement := by
  unfold Parisi.csOffsetsStatement
  intro d L b s Z
  exact ⟨offsets_card_le b s Z, fun h => mem_offsets_iff b s h Z⟩

end Parisi.ColumnSwap.Proofs

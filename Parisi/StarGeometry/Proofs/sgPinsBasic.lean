module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side} {m : ℕ}

private theorem mem_sgPins_iff {S : Fin m → Finset (Torus d L)} {x : Torus d L} :
    x ∈ sgPins S ↔ x = 0 ∨ x = unit d L ∨ x ∈ (Finset.univ : Finset (Fin m)).biUnion S ∨
      ∃ y ∈ (Finset.univ : Finset (Fin m)).biUnion S, unit d L - y = x := by
  simp only [sgPins, Finset.mem_insert, Finset.mem_union, Finset.mem_image]

private theorem zero_mem_sgPins (S : Fin m → Finset (Torus d L)) :
    (0 : Torus d L) ∈ sgPins S :=
  (mem_sgPins_iff).2 (Or.inl rfl)

private theorem unit_mem_sgPins (S : Fin m → Finset (Torus d L)) :
    unit d L ∈ sgPins S :=
  (mem_sgPins_iff).2 (Or.inr (Or.inl rfl))

private theorem symmetric_sgPins (S : Fin m → Finset (Torus d L)) :
    symmetricPins (sgPins S) := by
  unfold symmetricPins
  intro x hx
  rcases (mem_sgPins_iff).1 hx with h | h | h | ⟨y, hy, rfl⟩
  · subst h
    rw [sub_zero]
    exact unit_mem_sgPins S
  · subst h
    rw [sub_self]
    exact zero_mem_sgPins S
  · exact (mem_sgPins_iff).2 (Or.inr (Or.inr (Or.inr ⟨x, h, rfl⟩)))
  · rw [sub_sub_cancel]
    exact (mem_sgPins_iff).2 (Or.inr (Or.inr (Or.inl hy)))

private theorem subset_sgPins (S : Fin m → Finset (Torus d L)) (j : Fin m) :
    S j ⊆ sgPins S := by
  intro x hx
  exact (mem_sgPins_iff).2
    (Or.inr (Or.inr (Or.inl (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩))))

public theorem sgPinsBasic : Parisi.sgPinsBasicStatement := by
  unfold sgPinsBasicStatement
  intro d L m S
  exact ⟨symmetric_sgPins S, zero_mem_sgPins S, unit_mem_sgPins S,
    fun j => subset_sgPins S j⟩

end Parisi.StarGeometry.Proofs

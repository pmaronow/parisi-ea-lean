module
public import Parisi.PinLikelihood.Statements.Rows

namespace Parisi.PinLikelihood.Proofs

open Parisi.Local
open scoped Classical

private theorem plOffDiagonal_no_common_edge {d : Dim} {L : Side}
    (B : Finset (Torus d L)) (y w : Torus d L) (hyw : y ≠ w)
    (e : Edge (Torus d L))
    (hy : y ∉ B ∧ Sum.inr e ∈ Parisi.Spatial.incident B ∧ y ∈ e.val)
    (hw : w ∉ B ∧ Sum.inr e ∈ Parisi.Spatial.incident B ∧ w ∈ e.val) : False := by
  obtain ⟨hyB, hinc, hye⟩ := hy
  obtain ⟨hwB, -, hwe⟩ := hw
  have hinc' := hinc
  unfold Parisi.Spatial.incident at hinc'
  rw [Finset.mem_filter] at hinc'
  obtain ⟨x, hxB, hxe⟩ := hinc'.2.2
  have hez : e.val = s(y, w) := (Sym2.mem_and_mem_iff hyw).mp ⟨hye, hwe⟩
  rw [hez, Sym2.mem_iff] at hxe
  rcases hxe with rfl | rfl
  · exact hyB hxB
  · exact hwB hxB

public theorem plOffDiagonal : Parisi.plOffDiagonalStatement := by
  intro p d L B y w hyw
  unfold Parisi.Local.lin Parisi.plRow
  apply Finset.sum_eq_zero
  intro c _
  rcases c with v | e
  · simp
  · simp only [Sum.elim_inr]
    by_cases h1 : y ∉ B ∧ Sum.inr e ∈ Parisi.Spatial.incident B ∧ y ∈ e.val
    · by_cases h2 : w ∉ B ∧ Sum.inr e ∈ Parisi.Spatial.incident B ∧ w ∈ e.val
      · exact (plOffDiagonal_no_common_edge B y w hyw e h1 h2).elim
      · simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

end Parisi.PinLikelihood.Proofs

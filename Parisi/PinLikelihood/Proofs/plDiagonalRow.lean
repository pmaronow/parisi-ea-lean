module
public import Parisi.PinLikelihood.Statements.Rows

open scoped Classical

namespace Parisi.PinLikelihood.Proofs

open Parisi

private theorem diagRow_pinned (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (y : Torus d L) (hy : y ∈ B) :
    Local.lin (plRow p B y) (plRow p B y) = plV p B y := by
  have hrow : ∀ c : Features (Torus d L), plRow p B y c = 0 := by
    intro c
    cases c with
    | inl x => simp [plRow]
    | inr e => simp [plRow, hy]
  simp [plV, hy, Local.lin, hrow]

private theorem diagRow_unpinned (p : Parameters) (d : Dim) (L : Side)
    (B : Finset (Torus d L)) (y : Torus d L) (hy : y ∉ B)
    (hEnum : plEnumerateStatement) (hEdge : plEdgeSquareStatement)
    (hProf : plProfileStatement) :
    Local.lin (plRow p B y) (plRow p B y) = plV p B y := by
  unfold plEnumerateStatement at hEnum
  unfold plEdgeSquareStatement at hEdge
  unfold plProfileStatement at hProf
  have hV : ValidProfile (torusK d L) := (hProf d L).1
  have hsite : ∀ x : Torus d L, plRow p B y (Sum.inl x) = 0 := fun x => by
    simp [plRow]
  have hlin : Local.lin (plRow p B y) (plRow p B y) =
      ∑ e : Edge (Torus d L), plRow p B y (Sum.inr e) ^ 2 := by
    simp [Local.lin, Fintype.sum_sum_type, hsite, sq]
  have hedge : ∀ e : Edge (Torus d L), plRow p B y (Sum.inr e) ^ 2 =
      if y ∈ e.val ∧ ∃ x ∈ B, x ∈ e.val then
        p.t * edgeEntry (torusK d L) e else 0 := by
    intro e
    exact hEdge p d L hV B y hy e

  let f : Sym2 (Torus d L) → ℝ := fun s => p.t * Sym2.lift
    ⟨fun i j => (torusK d L i j + torusK d L j i) / 2, fun i j => by simp only [add_comm]⟩ s
  have hfe : ∀ e : Edge (Torus d L), p.t * edgeEntry (torusK d L) e = f e.val := by
    intro e
    rfl
  have hsum : ∑ e : Edge (Torus d L), plRow p B y (Sum.inr e) ^ 2 =
      ∑ e : Edge (Torus d L),
        (if y ∈ e.val ∧ ∃ x ∈ B, x ∈ e.val then f e.val else 0) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hedge e]
    split_ifs
    · rw [hfe e]
    · rfl
  rw [hlin, hsum, hEnum (Torus d L) B y hy f]
  simp only [plV, hy, ite_false, Spatial.tiltVar]
  refine Finset.sum_congr rfl fun x _ => ?_
  show p.t * ((torusK d L x y + torusK d L y x) / 2) = p.t * torusK d L x y
  rw [hV.1 y x]
  ring

public theorem plDiagonalRow : Parisi.plDiagonalRowStatement := by
  unfold Parisi.plDiagonalRowStatement
  intro hEnum hEdge hProf p d L B y
  by_cases hy : y ∈ B
  · exact diagRow_pinned p d L B y hy
  · exact diagRow_unpinned p d L B y hy hEnum hEdge hProf

end Parisi.PinLikelihood.Proofs

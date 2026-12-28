module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open Parisi

private lemma pinEdge_nondiag {V : Type} {x y : V} (h : y ≠ x) :
    ¬ (s(x, y)).IsDiag :=
  fun hd => h (Sym2.mk_isDiag_iff.mp hd).symm

private lemma pinEdge_entry {V : Type} (K : Profile V) (hs : ∀ a b, K a b = K b a)
    (x y : V) (h : ¬ (s(x, y)).IsDiag) :
    edgeEntry K ⟨s(x, y), h⟩ = K x y := by
  show (K x y + K y x) / 2 = K x y
  rw [hs y x]
  ring

public theorem PsEdgeRow : Parisi.PsEdgeRowStatement := by
  unfold Parisi.PsEdgeRowStatement
  intro d L K hK x
  obtain ⟨hs, -, hd⟩ := hK
  rw [← Finset.sum_filter]
  symm
  refine (Finset.sum_erase Finset.univ (f := fun y => K x y) (a := x) (hd x)).symm.trans ?_
  refine Finset.sum_bij
    (fun y hy => (⟨s(x, y), pinEdge_nondiag (Finset.ne_of_mem_erase hy)⟩ :
      Edge (Torus d L))) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left _ _⟩
  · intro a _ b _ hab
    exact Sym2.congr_right.mp (congrArg Subtype.val hab)
  · intro e he
    have hx : x ∈ e.val := (Finset.mem_filter.mp he).2
    have hne : Sym2.Mem.other hx ≠ x := by
      intro h
      apply e.property
      have hspec := Sym2.other_spec hx
      rw [h] at hspec
      rw [← hspec]
      exact Sym2.mk_isDiag_iff.mpr rfl
    refine ⟨Sym2.Mem.other hx, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
    apply Subtype.ext
    exact Sym2.other_spec hx
  · intro y hy
    exact (pinEdge_entry K hs x y (pinEdge_nondiag (Finset.ne_of_mem_erase hy))).symm

end Parisi.PinSeries.Proofs

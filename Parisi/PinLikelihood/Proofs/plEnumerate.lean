module
public import Parisi.PinLikelihood.Statements.Rows

namespace Parisi.PinLikelihood.Proofs

open Finset

theorem plEnumerate_ne {V : Type} {B : Finset V} {x y : V} (hy : y ∉ B) (hx : x ∈ B) :
    x ≠ y := by
  intro h
  rw [h] at hx
  exact hy hx

theorem plEnumerate_notDiag {V : Type} {B : Finset V} {x y : V} (hy : y ∉ B) (hx : x ∈ B) :
    ¬ (Sym2.mk x y).IsDiag := by
  intro h
  exact plEnumerate_ne hy hx (Sym2.mk_isDiag_iff.1 h)

def plEnumerateEdge {V : Type} {B : Finset V} {y : V} (hy : y ∉ B) (x : V) (hx : x ∈ B) :
    {e : Sym2 V // ¬ e.IsDiag} :=
  ⟨Sym2.mk x y, plEnumerate_notDiag hy hx⟩

public theorem plEnumerate : Parisi.plEnumerateStatement := by
  unfold Parisi.plEnumerateStatement
  intro V _ _ B y hy f
  have hS :
      (∑ e : Edge V, if y ∈ e.val ∧ ∃ x ∈ B, x ∈ e.val then f e.val else 0) =
        ∑ e ∈ (Finset.univ : Finset (Edge V)).filter
          (fun e : Edge V => y ∈ e.val ∧ ∃ x ∈ B, x ∈ e.val), f e.val :=
    (Finset.sum_filter _ _).symm
  rw [hS]
  symm
  refine Finset.sum_bij (fun x hx => plEnumerateEdge hy x hx) ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, x, hx, ?_⟩
    · exact Sym2.mem_mk_right x y
    · exact Sym2.mem_mk_left x y
  · intro x1 h1 x2 h2 heq
    have h' : Sym2.mk x1 y = Sym2.mk x2 y := congrArg Subtype.val heq
    rcases Sym2.eq_iff.1 h' with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (plEnumerate_ne hy h1)
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨_, hye, x, hxB, hxe⟩ := he
    have hz : e.val = Sym2.mk x y :=
      (Sym2.mem_and_mem_iff (plEnumerate_ne hy hxB)).1 ⟨hxe, hye⟩
    refine ⟨x, hxB, ?_⟩
    apply Subtype.ext
    exact hz.symm
  · intro x hx
    rfl

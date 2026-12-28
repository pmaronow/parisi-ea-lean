module
public import Parisi.ColumnSwap.Statements.Exchange

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial Parisi.ColumnSwap

private theorem csCombAux {d : Dim} {L : Side} {n v R : ℕ} (r : Torus d L)
    (hN : csFirstNodeStatement) (l : Kids d L) :
    (∀ a ∈ l, a.2.OK r n v R) → ∀ x, First n (fun σ => combine l σ x) := by
  induction l with
  | nil =>
    intro _ x σ τ _
    simp [combine, evalList]
  | cons a l ih =>
    intro hl x σ τ h
    have ha : a.2.OK r n v R := hl a (by simp)
    have hl' : ∀ b ∈ l, b.2.OK r n v R := fun b hb => hl b (by simp [hb])
    have h1 : result a.2 σ x = result a.2 τ x := hN a.2 r n v R ha x σ τ h
    have h2 : evalList l (fun N => result N σ x) = evalList l (fun N => result N τ x) :=
      ih hl' x σ τ h
    show a.1 * result a.2 σ x + evalList l (fun N => result N σ x) =
      a.1 * result a.2 τ x + evalList l (fun N => result N τ x)
    rw [h1, h2]

public theorem csCombinationSlots : Parisi.csCombinationSlotsStatement := by
  intro hN d L l r n v R hl x
  exact csCombAux r hN l hl x

end Parisi.ColumnSwap.Proofs

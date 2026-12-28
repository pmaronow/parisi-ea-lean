module
public import Parisi.ColumnSwap.Statements.Schur

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

private theorem move_turn_eq_on {d : Dim} {L : Side} (b s z y : Torus d L)
    (σ : Config d L) (A : Finset (Torus d L))
    (h1 : y - z + b ∉ A) (h2 : y - z + b + s ∉ A) :
    ∀ x ∈ A, ∀ i, move (turn b s y σ) z i x = move σ z i x := by
  intro x hx i
  have e1 : z + x ≠ y + b := by
    intro h
    apply h1
    have e : y - z + b = x := by
      calc y - z + b = (y + b) - z := by abel
        _ = (z + x) - z := by rw [h]
        _ = x := by abel
    rw [e]
    exact hx
  have e2 : z + x ≠ y + b + s := by
    intro h
    apply h2
    have e : y - z + b + s = x := by
      calc y - z + b + s = (y + b + s) - z := by abel
        _ = (z + x) - z := by rw [h]
        _ = x := by abel
    rw [e]
    exact hx
  simp only [move, turn, Function.comp_apply]
  rw [Equiv.swap_apply_of_ne_of_ne e1 e2]

public theorem csAtomChange : Parisi.csAtomChangeStatement := by
  unfold Parisi.csAtomChangeStatement
  intro d L n a b s z y σ hA h1 h2
  exact hA (move σ z) (move (turn b s y σ) z)
    (fun i _ x hx => (move_turn_eq_on b s z y σ a.offsets h1 h2 x hx i).symm)

end Parisi.ColumnSwap.Proofs

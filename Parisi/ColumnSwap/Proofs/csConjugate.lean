module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

private theorem swap_reflect {T : Type} [AddCommGroup T] [DecidableEq T]
    (a p q p' q' x : T) (hp : p' = a - q) (hq : q' = a - p) :
    Equiv.swap p' q' (a - x) = a - Equiv.swap p q x := by
  subst hp hq
  have hr : Function.Injective (fun w : T => a - w) := fun u v h => by simpa using h
  have h : Equiv.swap (a - q) (a - p) (a - x) = a - Equiv.swap q p x :=
    hr.swap_apply q p x
  rw [h, Equiv.swap_comm q p]

public theorem csConjugate : Parisi.csConjugateStatement := by
  intro d L b s z y σ
  dsimp only
  funext i x
  simp only [Parisi.ColumnSwap.turn, Parisi.Spatial.flipped, Function.comp_apply]
  congr 1
  exact (swap_reflect (z+z+(b+b+s)) (y+b) (y+b+s) (z+z-y+b) (z+z-y+b+s) x
    (by abel) (by abel)).symm

end Parisi.ColumnSwap.Proofs

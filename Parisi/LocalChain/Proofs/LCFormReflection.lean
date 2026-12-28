module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem value_congr_move {d : Dim} {L : Side} (F : Form d L)
    {σ τ : Config d L} {x y : Torus d L} (h : move σ x = move τ y) :
    F.value σ x = F.value τ y := by
  unfold Form.value
  rw [h]

private theorem move_flip_eq {d : Dim} {L : Side} (σ : Config d L)
    (a r x y : Torus d L) (h : y = a - r - x) :
    move (flipped σ a) x = move (flipped σ (y + y + r)) y := by
  funext i z
  subst h
  simp only [move, flipped]
  congr 1
  abel

public theorem LCFormReflection : Parisi.LCFormReflectionStatement := by
  intro d L F r
  constructor
  · intro hodd
    unfold IsOdd at hodd
    intro σ x a
    have hmv := move_flip_eq σ a r x (a - r - x) rfl
    exact (value_congr_move F hmv).trans (hodd σ (a - r - x))
  · intro heven
    unfold IsEven at heven
    intro σ x a
    have hmv := move_flip_eq σ a r x (a - r - x) rfl
    exact (value_congr_move F hmv).trans (heven σ (a - r - x))

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormReflection : Parisi.LCFormReflectionStatement :=
  Parisi.LocalChain.Proofs.LCFormReflection

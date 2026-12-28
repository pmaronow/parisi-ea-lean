module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath
open Parisi.Spatial

private theorem posAt_cons_succ_site {d : Dim} {L : Side} {j : ℕ} (s : ℝ)
    (x y : Vec d L) (w : Hist d L j) (k : ℕ) (a : Torus d L) :
    posAt s x (Fin.cons y w : Hist d L (j+1)) (k+1) a =
      posAt s (advance s x y) w k a := by
  unfold posAt advance
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
    Nat.zero_lt_succ, ite_true, add_lt_add_iff_right]
  ring

public theorem auxPathPosition : Parisi.auxPathPositionStatement := by
  unfold Parisi.auxPathPositionStatement
  intro d L s x y j w k
  funext a
  exact posAt_cons_succ_site s x y w k a

end Parisi.AuxPath.Proofs

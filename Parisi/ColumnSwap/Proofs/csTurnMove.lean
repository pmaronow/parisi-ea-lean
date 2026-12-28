module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

private theorem swap_add_left {d : Dim} {L : Side} (z x y w : Torus d L) :
    Equiv.swap (z + x) (z + y) (z + w) = z + Equiv.swap x y w :=
  (add_right_injective z).swap_apply x y w

public theorem csTurnMove : Parisi.csTurnMoveStatement := by
  unfold Parisi.csTurnMoveStatement
  intro d L b s h z σ
  funext i w
  have e2 : z + h + b + s = z + (h + b + s) := by simp only [add_assoc]
  have e1 : z + h + b = z + (h + b) := add_assoc z h b
  simp only [Parisi.Spatial.move, Parisi.ColumnSwap.turn, Function.comp_apply]
  rw [e2, e1, swap_add_left]

end Parisi.ColumnSwap.Proofs

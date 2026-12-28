module
public import Parisi.ColumnSwap.Statements.Schur

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private theorem act_mul_apply {d : Dim} {L : Side} (P M : Mat d L) (v : Vec d L)
    (x : Torus d L) : act (mul P M) v x = act P (act M v) x := by
  simp only [act, mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

public theorem csActMul : Parisi.csActMulStatement := by
  intro d L P M v
  funext x
  exact act_mul_apply P M v x

end Parisi.ColumnSwap.Proofs

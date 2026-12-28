module
public import Parisi.GuerraFinite.Statements.Marks

namespace Parisi.GuerraFinite.Proofs

open Parisi

private theorem gfWalk_cons_succ {r : ℕ} {V : Type} (v : Fin (r+1) → ℝ)
    (y : V → ℝ) (z : Fin r → V → ℝ) (i : V) :
    gfWalk v (Fin.cons y z) i = Real.sqrt (v 0) * y i + gfWalk (Fin.tail v) z i := by
  unfold gfWalk
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]

public theorem GFPayCons : Parisi.GFPayConsStatement := by
  intro V _ r v f x y z
  simp only [gfPay, gfShift]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gfWalk_cons_succ, add_assoc]

end Parisi.GuerraFinite.Proofs

module
public import Parisi.ColumnSwap.Statements.Shorten

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

private theorem act_const_mul_apply {d : Dim} {L : Side} (M : Mat d L) (t : ℝ)
    (v : Vec d L) (z : Torus d L) :
    act M (fun y => t * v y) z = t * act M v z := by
  unfold act
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

public theorem csPieceAction : Parisi.csPieceActionStatement := by
  intro hAct d L c ψ V b s t hEq σ z
  have hD : act (deltaMat c.mid.value b s σ (shifted c.right b s σ true)) (ψ.value σ)
      = fun y => t * V.value σ y :=
    funext fun y => hEq σ y
  have hmul := hAct (matrix c.left σ) (deltaMat c.mid.value b s σ (shifted c.right b s σ true))
    (ψ.value σ)
  show act (mul (matrix c.left σ) (deltaMat c.mid.value b s σ (shifted c.right b s σ true)))
      (ψ.value σ) z = t * act (matrix c.left σ) (V.value σ) z
  rw [hmul, hD]
  exact act_const_mul_apply (matrix c.left σ) t (V.value σ) z

end Parisi.ColumnSwap.Proofs

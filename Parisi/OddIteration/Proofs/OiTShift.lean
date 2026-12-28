module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem oiT_move_move (σ : Config d L) (a b : Torus d L) :
    move (move σ a) b = move σ (a + b) := by
  funext i z
  simp only [move, add_assoc]

private theorem oiT_move_flipped (σ : Config d L) (a : Torus d L) :
    move σ a = flipped (flipped σ a) 0 := by
  funext i z
  simp only [move, flipped, zero_sub, sub_neg_eq_add]

private theorem oiT_value_move (F : Form d L) (σ : Config d L) (a y : Torus d L) :
    F.value (move σ a) y = F.value σ (a + y) := by
  simp only [Form.value, oiT_move_move]

private theorem oiT_matrix_move (J : Chain d L) (r : Torus d L)
    (hfl : ∀ (σ : Config d L) (x y a : Torus d L),
      matrix J (flipped σ a) false x y = matrix J σ false (a - r - x) (a - r - y))
    (σ : Config d L) (a x y : Torus d L) :
    matrix J (move σ a) false x y = matrix J σ false (x + a) (y + a) := by
  rw [oiT_move_flipped σ a, hfl (flipped σ a) x y 0, hfl σ (0 - r - x) (0 - r - y) a]
  have e1 : a - r - (0 - r - x) = x + a := by abel
  have e2 : a - r - (0 - r - y) = y + a := by abel
  rw [e1, e2]

public theorem OiTShift : Parisi.oiTShiftStatement := by
  unfold Parisi.oiTShiftStatement
  intro d L hF J r n R F hJ σ a
  unfold chainFacts at hF
  have hfl : ∀ (σ : Config d L) (x y a : Torus d L),
      matrix J (flipped σ a) false x y = matrix J σ false (a - r - x) (a - r - y) :=
    (hF.2 J r n R hJ).1
  simp only [applyChain, act, oiT_matrix_move J r hfl σ a, oiT_value_move]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun y => ?_)
  simp only [Equiv.coe_addRight, zero_add]
  rw [add_comm a y]

end Parisi.OddIteration.Proofs

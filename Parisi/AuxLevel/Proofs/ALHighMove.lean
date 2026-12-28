module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem u_move_shift {d : Dim} {L : Side} (σ : Config d L) (x : Torus d L) :
    u (move σ x) 0 1 = alShift x (u σ 0 1) := by
  funext y
  simp only [u, move, alShift]
  rw [add_comm y x]

private theorem torusK_shift_inv {d : Dim} {L : Side} (hT : alTranslation d L) :
    ∀ x y z : Torus d L, torusK d L (x + z) (y + z) = torusK d L x y := by
  intro x y z
  simp only [torusK, hT x y z]

private theorem diff_alShift {d : Dim} {L : Side} (e x : Torus d L) (w : Vec d L) :
    diff e (alShift x w) = alShift x (diff e w) := by
  funext y
  simp only [diff, alShift]
  rw [add_right_comm y e x]

public theorem ALHighMove : Parisi.ALHighMoveStatement := by
  unfold Parisi.ALHighMoveStatement
  intro d L hShift hSF hT σ x
  have hP : IsProjection (high d L) := by
    unfold SpectrumFacts at hSF
    exact hSF.2.2.2.1
  have hK : ∀ w : Vec d L,
      act (torusK d L) (alShift x w) = alShift x (act (torusK d L) w) :=
    fun w => hShift (torusK d L) (torusK_shift_inv hT) x w
  have hH : ∀ w : Vec d L,
      act (high d L) (alShift x w) = alShift x (act (high d L) w) :=
    fun w => hShift (high d L) hP.2.2.2.1 x w
  show act (high d L) (diff (unit d L) (act (torusK d L) (u (move σ x) 0 1))) 0 =
    act (high d L) (diff (unit d L) (act (torusK d L) (u σ 0 1))) x
  rw [u_move_shift σ x, hK, diff_alShift, hH]
  simp only [alShift, zero_add]

end Parisi.AuxLevel.Proofs

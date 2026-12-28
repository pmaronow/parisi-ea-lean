module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

private theorem move_flipped_shift {d : Dim} {L : Side}
    (σ : Parisi.Spatial.Config d L) (a r y : Parisi.Torus d L) :
    Parisi.Spatial.move (Parisi.Spatial.flipped σ a) y =
      Parisi.Spatial.move (Parisi.Spatial.flipped σ ((a - r - y) + (a - r - y) + r))
        (a - r - y) := by
  funext i z
  simp only [Parisi.Spatial.move, Parisi.Spatial.flipped]
  congr 1
  abel

private theorem value_congr {d : Dim} {L : Side}
    (F : Parisi.Spatial.Form d L) (σ τ : Parisi.Spatial.Config d L)
    (x y : Parisi.Torus d L)
    (h : Parisi.Spatial.move σ x = Parisi.Spatial.move τ y) :
    F.value σ x = F.value τ y := by
  unfold Parisi.Spatial.Form.value
  rw [h]

private theorem reflect_odd_pt {d : Dim} {L : Side}
    (U : Parisi.Spatial.Form d L) (r : Parisi.Torus d L)
    (hU : Parisi.Spatial.IsOdd r U.value)
    (σ : Parisi.Spatial.Config d L) (a y : Parisi.Torus d L) :
    U.value (Parisi.Spatial.flipped σ a) y = - U.value σ (a - r - y) := by
  rw [value_congr U _ _ _ _ (move_flipped_shift σ a r y)]
  exact hU σ (a - r - y)

private theorem reflect_even_pt {d : Dim} {L : Side}
    (U : Parisi.Spatial.Form d L) (r : Parisi.Torus d L)
    (hU : Parisi.Spatial.IsEven r U.value)
    (σ : Parisi.Spatial.Config d L) (a y : Parisi.Torus d L) :
    U.value (Parisi.Spatial.flipped σ a) y = U.value σ (a - r - y) := by
  rw [value_congr U _ _ _ _ (move_flipped_shift σ a r y)]
  exact hU σ (a - r - y)

public theorem csReflectForm : Parisi.csReflectFormStatement := by
  unfold Parisi.csReflectFormStatement
  intro d L U r
  exact ⟨fun hU σ a y => reflect_odd_pt U r hU σ a y,
    fun hU σ a y => reflect_even_pt U r hU σ a y⟩

end Parisi.ColumnSwap.Proofs

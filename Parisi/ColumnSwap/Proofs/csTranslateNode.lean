module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

private theorem move_move_translate {d : Dim} {L : Side} (σ : Parisi.Spatial.Config d L)
    (a b : Torus d L) :
    Parisi.Spatial.move (Parisi.Spatial.move σ a) b = Parisi.Spatial.move σ (a + b) := by
  funext i z
  simp only [Parisi.Spatial.move, add_assoc]

private theorem form_value_translate {d : Dim} {L : Side} (F : Parisi.Spatial.Form d L)
    (σ : Parisi.Spatial.Config d L) (a y : Torus d L) :
    F.value (Parisi.Spatial.move σ a) y = F.value σ (a + y) := by
  simp only [Parisi.Spatial.Form.value, move_move_translate]

public theorem csTranslateNode : Parisi.csTranslateNodeStatement := by
  unfold Parisi.csTranslateNodeStatement Parisi.ColumnSwap.covariant
  intro hConv hMat d L hd hS N σ x

  have hmat : ∀ y : Torus d L,
      Parisi.Spatial.matrix N.chain (Parisi.Spatial.move σ x) false 0 y =
        Parisi.Spatial.matrix N.chain σ false (x + 0) (x + y) :=
    fun y => (hMat hConv hd hS N.chain σ x 0 y).symm
  have hF : ∀ y : Torus d L,
      N.input.value (Parisi.Spatial.move σ x) y = N.input.value σ (x + y) :=
    fun y => form_value_translate N.input σ x y

  have hR : (∑ y : Torus d L,
        Parisi.Spatial.matrix N.chain (Parisi.Spatial.move σ x) false 0 y *
          N.input.value (Parisi.Spatial.move σ x) y) =
      ∑ y : Torus d L,
        Parisi.Spatial.matrix N.chain σ false (x + 0) (x + y) * N.input.value σ (x + y) :=
    Finset.sum_congr rfl (fun y _ => by rw [hmat y, hF y])

  have hS2 : (∑ y : Torus d L,
        Parisi.Spatial.matrix N.chain σ false (x + 0) (x + y) * N.input.value σ (x + y)) =
      ∑ z : Torus d L, Parisi.Spatial.matrix N.chain σ false (x + 0) z * N.input.value σ z :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun y => rfl)
  show (∑ y : Torus d L, Parisi.Spatial.matrix N.chain σ false x y * N.input.value σ y) =
    ∑ y : Torus d L,
      Parisi.Spatial.matrix N.chain (Parisi.Spatial.move σ x) false 0 y *
        N.input.value (Parisi.Spatial.move σ x) y
  rw [hR, hS2, add_zero]

end Parisi.ColumnSwap.Proofs

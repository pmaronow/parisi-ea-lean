module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

private theorem csTM_move_add {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (a x : Parisi.Torus d L) :
    Parisi.Spatial.move σ (a + x) = Parisi.Spatial.move (Parisi.Spatial.move σ a) x := by
  funext i z
  simp only [Parisi.Spatial.move, add_assoc]

private theorem csTM_value {d : Parisi.Dim} {L : Parisi.Side}
    (C : Parisi.Spatial.Form d L) (σ : Parisi.Spatial.Config d L) (a x : Parisi.Torus d L) :
    C.value σ (a + x) = C.value (Parisi.Spatial.move σ a) x := by
  simp only [Parisi.Spatial.Form.value, csTM_move_add]

private theorem csTM_identity {d : Parisi.Dim} {L : Parisi.Side} (a u v : Parisi.Torus d L) :
    Parisi.Spatial.identity d L (a + u) (a + v) = Parisi.Spatial.identity d L u v := by
  simp only [Parisi.Spatial.identity, add_right_inj]

private theorem csTM_factor {d : Parisi.Dim} {L : Parisi.Side}
    (h : Parisi.csTranslateConvStatement) (hd : Parisi.ColumnSwap.distOK d L)
    (hs : Parisi.Spatial.SpectrumFacts d L) (σ : Parisi.Spatial.Config d L)
    (a : Parisi.Torus d L) (f : Parisi.Spatial.Factor d L) (u v : Parisi.Torus d L) :
    Parisi.Spatial.factorValue false σ f (a + u) (a + v) =
      Parisi.Spatial.factorValue false (Parisi.Spatial.move σ a) f u v := by
  cases f with
  | conv s => exact h hd hs s a u v
  | mult C =>
    show Parisi.Spatial.diag (C.value σ) (a + u) (a + v) =
      Parisi.Spatial.diag (C.value (Parisi.Spatial.move σ a)) u v
    simp only [Parisi.Spatial.diag]
    by_cases huv : u = v
    · rw [huv]
      simp only [↓reduceIte]
      exact csTM_value C σ a v
    · have hne : a + u ≠ a + v := fun e => huv (add_left_cancel e)
      simp only [hne, huv, ↓reduceIte]

private theorem csTM_mul {d : Parisi.Dim} {L : Parisi.Side}
    (A B A' B' : Parisi.Spatial.Mat d L) (a x y : Parisi.Torus d L)
    (hA : ∀ u v, A (a + u) (a + v) = A' u v) (hB : ∀ u v, B (a + u) (a + v) = B' u v) :
    Parisi.Spatial.mul A B (a + x) (a + y) = Parisi.Spatial.mul A' B' x y := by
  unfold Parisi.Spatial.mul
  calc ∑ z, A (a + x) z * B z (a + y)
      = ∑ z, A (a + x) (a + z) * B (a + z) (a + y) :=
        (Equiv.sum_comp (Equiv.addLeft a) (fun z => A (a + x) z * B z (a + y))).symm
    _ = ∑ z, A' x z * B' z y :=
        Finset.sum_congr rfl fun z _ => by rw [hA x z, hB z y]

private theorem csTM_matrix {d : Parisi.Dim} {L : Parisi.Side}
    (h : Parisi.csTranslateConvStatement) (hd : Parisi.ColumnSwap.distOK d L)
    (hs : Parisi.Spatial.SpectrumFacts d L) (σ : Parisi.Spatial.Config d L)
    (a : Parisi.Torus d L) (J : Parisi.Spatial.Chain d L) :
    ∀ x y : Parisi.Torus d L,
      Parisi.Spatial.matrix J σ false (a + x) (a + y) =
        Parisi.Spatial.matrix J (Parisi.Spatial.move σ a) false x y := by
  induction J with
  | nil =>
    intro x y
    show Parisi.Spatial.identity d L (a + x) (a + y) = Parisi.Spatial.identity d L x y
    exact csTM_identity a x y
  | cons f J ih =>
    intro x y
    show Parisi.Spatial.mul (Parisi.Spatial.factorValue false σ f)
        (Parisi.Spatial.matrix J σ false) (a + x) (a + y) =
      Parisi.Spatial.mul (Parisi.Spatial.factorValue false (Parisi.Spatial.move σ a) f)
        (Parisi.Spatial.matrix J (Parisi.Spatial.move σ a) false) x y
    exact csTM_mul (Parisi.Spatial.factorValue false σ f) (Parisi.Spatial.matrix J σ false)
      (Parisi.Spatial.factorValue false (Parisi.Spatial.move σ a) f)
      (Parisi.Spatial.matrix J (Parisi.Spatial.move σ a) false) a x y
      (csTM_factor h hd hs σ a f) ih

public theorem csTranslateMatrix : Parisi.csTranslateMatrixStatement := by
  unfold Parisi.csTranslateMatrixStatement
  intro h d L hd hs J σ a x y
  exact csTM_matrix h hd hs σ a J x y

end Parisi.ColumnSwap.Proofs

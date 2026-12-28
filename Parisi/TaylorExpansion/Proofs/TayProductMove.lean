module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

private theorem tp_first_mono {d : Dim} {L : Side} {n q : ℕ}
    {F : Parisi.Spatial.Test d L} (h : n ≤ q) (hF : Parisi.Spatial.First n F) :
    Parisi.Spatial.First q F :=
  fun σ τ hst => hF σ τ fun i hi => hst i (lt_of_lt_of_le hi h)

private theorem tp_first_mul {d : Dim} {L : Side} {n : ℕ}
    {F G : Parisi.Spatial.Test d L}
    (hF : Parisi.Spatial.First n F) (hG : Parisi.Spatial.First n G) :
    Parisi.Spatial.First n (fun σ => F σ * G σ) :=
  fun σ τ hst => by
    show F σ * G σ = F τ * G τ
    rw [hF σ τ hst, hG σ τ hst]

private theorem tp_first_neg {d : Dim} {L : Side} {n : ℕ}
    {F : Parisi.Spatial.Test d L} (hF : Parisi.Spatial.First n F) :
    Parisi.Spatial.First n (fun σ => -F σ) :=
  fun σ τ hst => by
    show -F σ = -F τ
    rw [hF σ τ hst]

private theorem tp_first_sum {d : Dim} {L : Side} {n : ℕ} {ι : Type} [Fintype ι]
    (f : ι → Parisi.Spatial.Test d L) (hf : ∀ y, Parisi.Spatial.First n (f y)) :
    Parisi.Spatial.First n (fun σ => ∑ y, f y σ) :=
  fun σ τ hst => by
    show ∑ y, f y σ = ∑ y, f y τ
    exact Finset.sum_congr rfl fun y _ => hf y σ τ hst

private theorem tp_move_move {d : Dim} {L : Side} (σ : Parisi.Spatial.Config d L)
    (x y : Parisi.Torus d L) :
    Parisi.Spatial.move (Parisi.Spatial.move σ x) y = Parisi.Spatial.move σ (x + y) := by
  funext i z
  simp only [Parisi.Spatial.move]
  rw [add_assoc]

private theorem tp_value_move {d : Dim} {L : Side} (F : Parisi.Spatial.Form d L)
    (σ : Parisi.Spatial.Config d L) (x y : Parisi.Torus d L) :
    F.value (Parisi.Spatial.move σ x) y = F.value σ (x + y) := by
  simp only [Parisi.Spatial.Form.value, tp_move_move]

public theorem TayProductMove : Parisi.TayProductMoveStatement := by
  unfold Parisi.TayProductMoveStatement
  intro d L hslots hmove N r n v R q S F P hN hFn hnq hP
  dsimp only
  obtain ⟨hFirst, hChain, -⟩ := hslots
  obtain ⟨hch, hsmall, -, -⟩ := hN
  obtain ⟨hvalid, -⟩ := hsmall
  have hIn : Parisi.Spatial.FieldFirst n N.input.value := hFirst N.input n R hvalid
  have hPf : Parisi.Spatial.FieldFirst q P.value := hFirst P q S hP
  have hFf : Parisi.Spatial.First q (fun σ => F.value σ 0) :=
    tp_first_mono hnq (hFn 0)
  have hg : ∀ y, Parisi.Spatial.First q (fun σ =>
      Parisi.Spatial.matrix N.chain σ false 0 y * N.input.value σ y * P.value σ y) := by
    intro y
    have h1 : Parisi.Spatial.First q (fun σ => Parisi.Spatial.matrix N.chain σ false 0 y) :=
      tp_first_mono hnq (hChain N.chain r n R hch 0 y)
    exact tp_first_mul (tp_first_mul h1 (tp_first_mono hnq (hIn y))) (hPf y)
  have hS : Parisi.Spatial.First q (fun σ =>
      -(∑ y, Parisi.Spatial.matrix N.chain σ false 0 y * N.input.value σ y * P.value σ y)) :=
    tp_first_neg (tp_first_sum (fun y σ =>
      Parisi.Spatial.matrix N.chain σ false 0 y * N.input.value σ y * P.value σ y) hg)
  refine ⟨?_, ?_⟩
  · exact tp_first_mul hFf hS
  · unfold Parisi.tayMoves
    intro σ x
    show F.value σ x * Parisi.taySumAt N P σ x =
      F.value (Parisi.Spatial.move σ x) 0 * Parisi.taySumAt N P (Parisi.Spatial.move σ x) 0
    have h1 : ∀ y, Parisi.Spatial.matrix N.chain (Parisi.Spatial.move σ x) false 0 y *
          N.input.value (Parisi.Spatial.move σ x) y * P.value (Parisi.Spatial.move σ x) y =
        Parisi.Spatial.matrix N.chain σ false x (x + y) * N.input.value σ (x + y) *
          P.value σ (x + y) := by
      intro y
      rw [hmove N.chain σ x 0 y, add_zero, tp_value_move N.input σ x y, tp_value_move P σ x y]
    have key : ∑ y, Parisi.Spatial.matrix N.chain (Parisi.Spatial.move σ x) false 0 y *
          N.input.value (Parisi.Spatial.move σ x) y * P.value (Parisi.Spatial.move σ x) y =
        ∑ y, Parisi.Spatial.matrix N.chain σ false x y * N.input.value σ y * P.value σ y := by
      simp only [h1]
      exact Equiv.sum_comp (Equiv.addLeft x)
        (fun z => Parisi.Spatial.matrix N.chain σ false x z * N.input.value σ z * P.value σ z)
    rw [tp_value_move F σ x 0, add_zero]
    simp only [Parisi.taySumAt]
    rw [key]

end Parisi.TaylorExpansion.Proofs

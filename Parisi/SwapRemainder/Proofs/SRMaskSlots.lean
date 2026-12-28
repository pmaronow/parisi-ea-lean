module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

private theorem agree_le {d : Parisi.Dim} {L : Parisi.Side} {n k : ℕ}
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < n + k, σ i = τ i) :
    ∀ i < n, σ i = τ i :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right n k))

private theorem move_agree {d : Parisi.Dim} {L : Parisi.Side} (sw : Bool)
    (b s y : Parisi.Torus d L) {n : ℕ} {σ τ : Parisi.Spatial.Config d L}
    (h : ∀ i < n, σ i = τ i) :
    ∀ i < n, Parisi.sRMaskMove sw b s y σ i = Parisi.sRMaskMove sw b s y τ i := by
  intro i hi
  cases sw <;> simp [Parisi.sRMaskMove, h i hi]

private theorem test_first {d : Parisi.Dim} {L : Parisi.Side} (N : Parisi.Spatial.Node d L)
    (F : Parisi.Spatial.Form d L) (B : Finset (Parisi.Torus d L)) (n k : ℕ)
    (b s x y : Parisi.Torus d L)
    (hH : Parisi.Spatial.FieldFirst (n + k) (Parisi.sRHits n k B))
    (hF : Parisi.Spatial.FieldFirst n F.value)
    (hI : Parisi.Spatial.FieldFirst n N.input.value)
    (hM : ∀ x y, Parisi.Spatial.First n (fun σ => Parisi.Spatial.matrix N.chain σ false x y)) :
    Parisi.Spatial.First (n + k) (Parisi.sRMaskTest N F B n k b s x y) := by
  intro σ τ hστ
  have hn := agree_le hστ
  have h1 : Parisi.sRHits n k B σ x = Parisi.sRHits n k B τ x := hH x σ τ hστ
  have h2 : F.value σ x = F.value τ x := hF x σ τ hn
  have h3 : Parisi.Spatial.matrix N.chain σ false x y
      = Parisi.Spatial.matrix N.chain τ false x y := hM x y σ τ hn
  have h4 : N.input.value σ y = N.input.value τ y := hI y σ τ hn
  by_cases hb : Parisi.sRMaskBad B b s x y
  · simp only [Parisi.sRMaskTest, hb, ↓reduceIte]
  · simp only [Parisi.sRMaskTest, Parisi.Spatial.interaction, hb, ↓reduceIte, h1, h2, h3, h4]

private theorem output_first {d : Parisi.Dim} {L : Parisi.Side} (N : Parisi.Spatial.Node d L)
    (F : Parisi.Spatial.Form d L) (B : Finset (Parisi.Torus d L)) (n k : ℕ)
    (b s : Parisi.Torus d L) (sw : Bool)
    (hH : Parisi.Spatial.FieldFirst (n + k) (Parisi.sRHits n k B))
    (hF : Parisi.Spatial.FieldFirst n F.value)
    (hI : Parisi.Spatial.FieldFirst n N.input.value)
    (hM : ∀ x y, Parisi.Spatial.First n (fun σ => Parisi.Spatial.matrix N.chain σ false x y)) :
    Parisi.Spatial.FieldFirst (n + k) (Parisi.sRMaskOutput N F B n k b s sw) := by
  intro y σ τ hστ
  show ∑ x, Parisi.sRMaskTest N F B n k b s x y (Parisi.sRMaskMove sw b s y σ)
    = ∑ x, Parisi.sRMaskTest N F B n k b s x y (Parisi.sRMaskMove sw b s y τ)
  exact Finset.sum_congr rfl fun x _ =>
    test_first N F B n k b s x y hH hF hI hM _ _ (move_agree sw b s y hστ)

public theorem SRMaskSlots : Parisi.SRMaskSlotsStatement := by
  unfold Parisi.SRMaskSlotsStatement
  intro d L N F B n k b s hH hF hI hM
  exact ⟨fun x y => test_first N F B n k b s x y hH hF hI hM,
    fun sw => output_first N F B n k b s sw hH hF hI hM⟩

end Parisi.SwapRemainder.Proofs

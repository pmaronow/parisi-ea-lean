module
public import Parisi.SwapRemainder.Statements.OddTail

namespace Parisi.SwapRemainder.Proofs

open Parisi

private lemma sROdd_swap_first {d : Dim} {L : Side} {x y : Torus d L} {n : ℕ}
    {G : Spatial.Test d L} (h : Spatial.First n G) :
    Spatial.First n (Spatial.swapTest x y G) := by
  intro σ τ hστ
  exact h (fun i => σ i ∘ Equiv.swap x y) (fun i => τ i ∘ Equiv.swap x y)
    (fun i hi => congrArg (fun g => g ∘ Equiv.swap x y) (hστ i hi))

private lemma sROdd_oneSwap_first {d : Dim} {L : Side} (b s y : Torus d L) {n : ℕ}
    {G : Spatial.Test d L} (h : Spatial.First n G) :
    Spatial.First n (Spatial.oneSwap b s y G) := by
  unfold Spatial.oneSwap
  exact sROdd_swap_first h

private lemma sROdd_gap_first {d : Dim} {L : Side} {n : ℕ} {U W : Spatial.Field d L}
    {b s : Torus d L} (hU : Spatial.FieldFirst n U) (hW : Spatial.FieldFirst n W) :
    Spatial.FieldFirst n (sROddGap U W b s) := by
  intro y σ τ hστ
  show |Spatial.oneSwap b s y (fun σ' => U σ' y) σ - W σ y| =
    |Spatial.oneSwap b s y (fun σ' => U σ' y) τ - W τ y|
  have hw : W σ y = W τ y := hW y σ τ hστ
  rw [sROdd_oneSwap_first b s y (hU y) σ τ hστ, hw]

private lemma sROdd_oscAt_first {d : Dim} {L : Side} {n : ℕ} {F : Spatial.Field d L}
    (hF : Spatial.FieldFirst n F) (s : Torus d L) :
    Spatial.FieldFirst n (sROddOscAt F s) := by
  intro x σ τ hστ
  have hs : ∀ y : Torus d L,
      Spatial.First n (Spatial.swapTest y (y + s) (fun τ' => F τ' x)) :=
    fun y => sROdd_swap_first (hF x)
  have h1 : F σ x = F τ x := hF x σ τ hστ
  show Real.sqrt (∑ y, (F σ x - Spatial.swapTest y (y + s) (fun τ' => F τ' x) σ) ^ 2) =
    Real.sqrt (∑ y, (F τ x - Spatial.swapTest y (y + s) (fun τ' => F τ' x) τ) ^ 2)
  rw [h1]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by rw [hs y σ τ hστ]

private lemma sROdd_expect_nonneg {d : Dim} {L : Side} {p : Parisi.Parameters}
    {i : Spatial.System}
    (hfin : Parisi.sRFinite (Spatial.expect (d := d) (L := L) p i ∅))
    {n : ℕ} {G : Spatial.Test d L} (hG : Spatial.First n G) (h0 : ∀ σ, 0 ≤ G σ) :
    0 ≤ Spatial.expect p i ∅ G := by
  obtain ⟨q, hq0, _, hq⟩ := hfin n
  rw [hq G hG]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hq0 z) (h0 _)

private lemma sROdd_mean_nonneg {V : Type} [Fintype V] (a : V → ℝ) (h : ∀ x, 0 ≤ a x) :
    0 ≤ Parisi.mean a := by
  unfold Parisi.mean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

private lemma sROdd_mean_le_osc {d : Dim} {L : Side} (p : Parisi.Parameters)
    (i : Spatial.System) (F : Spatial.Field d L) (s : Torus d L) :
    Parisi.mean (fun x => Spatial.expect p i ∅ (fun σ => sROddOscAt F s σ x)) ≤
      Spatial.osc p i F := by
  unfold Spatial.osc
  exact Finset.le_sup' (fun s' : Torus d L =>
    Parisi.mean (fun x => Spatial.expect p i ∅ (fun σ => sROddOscAt F s' σ x)))
    (Finset.mem_univ s)

public theorem SROddOsc : Parisi.SROddOscStatement := by
  intro p d L i hfin hmo n U W F b s a hU hW hF ha hgap
  have hle := hmo n (sROddGap U W b s) (sROddOscAt F s) a
    (sROdd_gap_first hU hW) (sROdd_oscAt_first hF s) hgap
  have hnn : 0 ≤ Parisi.mean (fun x => Spatial.expect p i ∅ (fun σ => sROddOscAt F s σ x)) :=
    sROdd_mean_nonneg _ fun x =>
      sROdd_expect_nonneg hfin (sROdd_oscAt_first hF s x) (fun σ => Real.sqrt_nonneg _)
  have hosc := sROdd_mean_le_osc p i F s
  exact ⟨hnn.trans hosc, hle.trans (mul_le_mul_of_nonneg_left hosc ha)⟩

end Parisi.SwapRemainder.Proofs

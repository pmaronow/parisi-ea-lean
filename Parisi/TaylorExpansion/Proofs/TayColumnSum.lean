module
public import Parisi.TaylorExpansion.Statements.Errors

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem first_mono {q n : ℕ} {F : Test d L} (h : n ≤ q) (hF : First n F) :
    First q F := by
  intro σ τ hst
  exact hF σ τ fun j hj => hst j (lt_of_lt_of_le hj h)

private theorem first_const {q : ℕ} (c : ℝ) : First q (fun _ : Config d L => c) := by
  intro σ τ _
  rfl

private theorem first_add {q : ℕ} {F G : Test d L} (hF : First q F) (hG : First q G) :
    First q (fun σ => F σ + G σ) := by
  intro σ τ hst
  show F σ + G σ = F τ + G τ
  rw [hF σ τ hst, hG σ τ hst]

private theorem first_sub {q : ℕ} {F G : Test d L} (hF : First q F) (hG : First q G) :
    First q (fun σ => F σ - G σ) := by
  intro σ τ hst
  show F σ - G σ = F τ - G τ
  rw [hF σ τ hst, hG σ τ hst]

private theorem first_mul {q : ℕ} {F G : Test d L} (hF : First q F) (hG : First q G) :
    First q (fun σ => F σ * G σ) := by
  intro σ τ hst
  show F σ * G σ = F τ * G τ
  rw [hF σ τ hst, hG σ τ hst]

private theorem first_swap {q : ℕ} {F : Test d L} (x z : Torus d L) (hF : First q F) :
    First q (swapTest x z F) := by
  intro σ τ hst
  show F (fun i => σ i ∘ Equiv.swap x z) = F (fun i => τ i ∘ Equiv.swap x z)
  exact hF _ _ fun j hj => by
    show σ j ∘ Equiv.swap x z = τ j ∘ Equiv.swap x z
    rw [hst j hj]

private theorem linear_cancel (E : Test d L →ₗ[ℝ] ℝ) (I c Q M : Test d L)
    (hM : ∀ σ, M σ = I σ * (1 + Q σ) - c σ) :
    -E (fun σ => I σ * Q σ) - E (fun σ => I σ - c σ) + E M = 0 := by
  have hM' : M = (fun σ => I σ * Q σ) + I - c := by
    funext σ
    simp only [Pi.sub_apply, Pi.add_apply, hM σ]
    ring
  have h2 : E (fun σ => I σ - c σ) = E I - E c := map_sub E I c
  have h3 : E M = E (fun σ => I σ * Q σ) + E I - E c := by
    rw [hM', map_sub, map_add]
  rw [h2, h3]
  ring

private theorem colsum_bad (p : Parameters) (hL : tayLinear p d L) (i : System)
    (B : Finset (Torus d L)) (m n : ℕ) (N : Node d L) (F P : Form d L) (b s x y : Torus d L)
    (hI : First n (interaction N F.value x y)) (hP : FieldFirst (n+4*m) P.value)
    (h : y + b ∈ shiftPins x B ∨ y + b + s ∈ shiftPins x B) :
    tayColumnSum p i B N F P b s x y = 0 := by
  obtain ⟨E, hE, -⟩ := hL i (shiftPins x B) (n + 4*m)
  have hI' : First (n+4*m) (interaction N F.value x y) :=
    first_mono (Nat.le_add_right n (4*m)) hI
  have hPy : First (n+4*m) (fun σ => P.value σ y) := hP y
  have ha : First (n+4*m) (fun σ => interaction N F.value x y σ * P.value σ y) :=
    first_mul hI' hPy
  have hc : First (n+4*m) (oneSwap b s y (interaction N F.value x y)) :=
    first_swap _ _ hI'
  have hd : First (n+4*m) (fun σ => interaction N F.value x y σ
      - oneSwap b s y (interaction N F.value x y) σ) :=
    first_sub hI' hc
  have hm : tayMiss B N F P b s x y = fun σ => interaction N F.value x y σ
      * (1 + P.value σ y) - oneSwap b s y (interaction N F.value x y) σ := by
    funext σ
    unfold tayMiss
    simp only [h, ↓reduceIte]
  have hmF : First (n+4*m) (tayMiss B N F P b s x y) := by
    rw [hm]
    exact first_sub (first_mul hI' (first_add (first_const 1) hPy)) hc
  have e1 := hE _ ha
  have e2 := hE _ hd
  have e3 := hE _ hmF
  unfold tayColumnSum
  rw [← e1, ← e2, ← e3]
  exact linear_cancel E (interaction N F.value x y) (oneSwap b s y (interaction N F.value x y))
    (fun σ => P.value σ y) (tayMiss B N F P b s x y) (fun σ => congrFun hm σ)

private theorem colsum_good (p : Parameters) (hL : tayLinear p d L) (i : System)
    (B : Finset (Torus d L)) (m n : ℕ) (N : Node d L) (F P : Form d L) (b s x y : Torus d L)
    (W : TayWords) (hs : s ≠ 0) (hI : First n (interaction N F.value x y))
    (hEnd : tayEndpoint p d L n m W) (hPoly : ∀ σ y, P.value σ y = tayPoly W (y+b) s σ)
    (h : ¬ (y + b ∈ shiftPins x B ∨ y + b + s ∈ shiftPins x B)) :
    HasSum (fun k => bin n k * taySigned p i B n m N F b s x y k)
      (tayColumnSum p i B N F P b s x y) := by
  obtain ⟨h1, h2⟩ := not_or.mp h
  have hH := (hEnd i (y + b) s hs (interaction N F.value x y) hI).2 (shiftPins x B) h1 h2
  obtain ⟨E, hE, -⟩ := hL i (shiftPins x B) (n + 4*m)
  have hz0 : expect p i (shiftPins x B) (fun _ : Config d L => (0:ℝ)) = 0 := by
    rw [← hE _ (first_const 0)]
    exact map_zero E
  have hm0 : tayMiss B N F P b s x y = fun _ : Config d L => (0:ℝ) := by
    funext σ
    unfold tayMiss
    simp only [h, ↓reduceIte]
  have hT : expect p i (shiftPins x B) (tayMiss B N F P b s x y) = 0 := by
    rw [hm0]
    exact hz0
  have hPp : expect p i (shiftPins x B) (fun σ => interaction N F.value x y σ * P.value σ y)
      = expect p i (shiftPins x B)
          (fun σ => interaction N F.value x y σ * tayPoly W (y+b) s σ) := by
    congr 1
    funext σ
    rw [hPoly σ y]
  have hSw : expect p i (shiftPins x B)
      (fun σ => interaction N F.value x y σ - oneSwap b s y (interaction N F.value x y) σ)
      = expect p i (shiftPins x B)
          (fun σ => interaction N F.value x y σ - swapTest (y+b) (y+b+s)
            (interaction N F.value x y) σ) := rfl
  have hEq : tayStep p i (shiftPins x B) W (y+b) s (interaction N F.value x y)
      = tayColumnSum p i B N F P b s x y := by
    unfold tayStep tayColumnSum
    linarith [hT, hSw, hPp]
  have hfun : (fun k => bin n k * taySigned p i B n m N F b s x y k)
      = fun k => bin n k * taylorTail p i m (y+b) s
          (fun σ => hits n k (shiftPins x B) σ * interaction N F.value x y σ) := by
    funext k
    unfold taySigned
    simp only [h, ↓reduceIte]
  rw [hfun, ← hEq]
  exact hH

public theorem TayColumnSum : Parisi.TayColumnSumStatement := by
  unfold Parisi.TayColumnSumStatement
  intro p d L hL i B m n N F P b s x y W hs hI hP hEnd hPoly
  by_cases h : y + b ∈ shiftPins x B ∨ y + b + s ∈ shiftPins x B
  · have hz : ∀ k, taySigned p i B n m N F b s x y k = 0 := by
      intro k
      unfold taySigned
      simp only [h, ↓reduceIte]
    have hf : (fun k => bin n k * taySigned p i B n m N F b s x y k) = fun _ => (0:ℝ) := by
      funext k
      rw [hz k, mul_zero]
    rw [hf, colsum_bad p hL i B m n N F P b s x y hI hP h]
    exact hasSum_zero
  · exact colsum_good p hL i B m n N F P b s x y W hs hI hEnd hPoly h

end Parisi.TaylorExpansion.Proofs

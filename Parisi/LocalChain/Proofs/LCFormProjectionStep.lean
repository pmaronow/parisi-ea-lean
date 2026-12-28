module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem valid_mono {d : Dim} {L : Side} {F : Form d L} {n R S : ℕ}
    (h : F.Valid n R) (hRS : R ≤ S) : F.Valid n S := by
  intro a ha
  obtain ⟨h1, h2, h3, h4⟩ := h a ha
  exact ⟨h1, h2, h3, fun x hx => le_trans (h4 x hx) hRS⟩

private theorem flipped_flipped' {d : Dim} {L : Side} (σ : Config d L) (a : Torus d L) :
    flipped (flipped σ a) a = σ := by
  funext i z
  simp [flipped]

private theorem half_abs (o : Bool) :
    |(if o then -(1/2 : ℝ) else 1/2)| = 1/2 := by
  cases o <;> norm_num

public theorem LCFormProjectionStep : Parisi.LCFormProjectionStepStatement := by
  intro hS hA hP hM hR
  unfold LCFormProjectionStatement
  intro d L F n R hF r o
  dsimp only
  have hflipVal : ∀ σ x, (lcFlip r F).value σ x = F.value (flipped σ (x+x+r)) x :=
    fun σ x => (hM F r r σ x).2.1
  have hflipMass : (lcFlip r F).mass = F.mass := (hP F (fun z => r - z)).1
  have hflipValid : (lcFlip r F).Valid n (radius r + R) := (hR F n R hF r r).2.1
  have hHalfValid : (lcScale (1/2 : ℝ) F).Valid n (radius r + R) :=
    valid_mono ((hS (1/2 : ℝ) F).1 n R hF) (Nat.le_add_left R (radius r))
  have hSignValid : (lcScale (if o then -(1/2 : ℝ) else 1/2) (lcFlip r F)).Valid n
      (radius r + R) :=
    (hS (if o then -(1/2 : ℝ) else 1/2) (lcFlip r F)).1 n (radius r + R) hflipValid
  have hAdd := hA (lcScale (1/2 : ℝ) F) (lcScale (if o then -(1/2 : ℝ) else 1/2) (lcFlip r F))
  have hValid : (lcProject o r F).Valid n (radius r + R) :=
    hAdd.1 n (radius r + R) hHalfValid hSignValid
  have hV : ∀ σ x, (lcProject o r F).value σ x =
      (F.value σ x + (if o then -1 else 1) * F.value (flipped σ (x+x+r)) x) / 2 := by
    intro σ x
    unfold lcProject
    rw [hAdd.2.2 σ x, (hS (1/2 : ℝ) F).2.2 σ x,
      (hS (if o then -(1/2 : ℝ) else 1/2) (lcFlip r F)).2.2 σ x, hflipVal σ x]
    cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hMassEq : (lcProject o r F).mass = F.mass := by
    unfold lcProject
    rw [hAdd.2.1, (hS (1/2 : ℝ) F).2.1,
      (hS (if o then -(1/2 : ℝ) else 1/2) (lcFlip r F)).2.1, hflipMass, half_abs o,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
  refine ⟨hValid, hMassEq, hV, ?_⟩
  cases o
  · show IsEven r (lcProject false r F).value
    unfold IsEven
    intro σ x
    rw [hV, hV, flipped_flipped']
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · show IsOdd r (lcProject true r F).value
    unfold IsOdd
    intro σ x
    rw [hV, hV, flipped_flipped']
    simp only [↓reduceIte]
    ring

end Parisi.LocalChain.Proofs

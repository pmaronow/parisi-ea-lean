module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial

private theorem addLeft_torusDist {d : Dim} {L : Side} (x a b : Torus d L) :
    torusDist ((Equiv.addLeft x : Equiv.Perm (Torus d L)) a)
      ((Equiv.addLeft x : Equiv.Perm (Torus d L)) b) = torusDist a b := by
  show torusDist (x + a) (x + b) = torusDist a b
  simp only [torusDist, Pi.add_apply, add_sub_add_left_eq_sub]

private theorem shifted_expect (p : Parameters) (d : Dim) (L : Side) (haux : auxFacts p d L)
    (i : System) (B : Finset (Torus d L)) (n : ℕ) (G : Field d L) (hG : FieldFirst n G)
    (hcov : covariant G) (x : Torus d L) :
    expect p i (shiftPins x B) (fun σ => G σ x) = expect p i B (fun σ => G σ 0) := by
  obtain ⟨-, -, -, -, -, -, -, hsym⟩ := haux
  have h := hsym i B n (fun σ => G σ 0) (hG 0) (Equiv.addLeft x) (addLeft_torusDist x)
  have hB : shiftPins x B = B.image (Equiv.addLeft x : Equiv.Perm (Torus d L)) := rfl
  have hfun : (fun σ : Config d L => G σ x) =
      (fun σ : Config d L => (fun τ : Config d L => G τ 0) (fun a => σ a ∘ (Equiv.addLeft x : Equiv.Perm (Torus d L)))) := by
    funext σ
    exact hcov σ x
  rw [hB, ← h, hfun]

public theorem csAtOrigin : Parisi.csAtOriginStatement := by
  unfold Parisi.csAtOriginStatement
  intro p d L _ haux i B n G hG hcov
  have : Nonempty (Torus d L) := ⟨0⟩
  have hcard : (Fintype.card (Torus d L) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : ∀ x : Torus d L, expect p i (shiftPins x B) (fun σ => G σ x) =
      expect p i B (fun σ => G σ 0) := fun x => shifted_expect p d L haux i B n G hG hcov x
  show mean (fun x => expect p i (shiftPins x B) (fun σ => G σ x)) = expect p i B (fun σ => G σ 0)
  simp only [hc]
  unfold mean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hcard

end Parisi.ColumnSwap.Proofs

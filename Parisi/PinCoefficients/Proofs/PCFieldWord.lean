module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory
open scoped Classical

private theorem chosen_prod_pow_eq {V : Type} [DecidableEq V] (B A : Finset V) (k : ℕ)
    (y : B → ℝ) :
    (∏ x : B, if x.val ∈ A then y x else 1) ^ k =
      Parisi.PC.mono (fun x : B => if x.val ∈ A then k else 0) y := by
  unfold Parisi.PC.mono
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : x.val ∈ A
  · simp [hx]
  · simp [hx]

private theorem chosen_mgf_le {V : Type} [DecidableEq V] (p : Parisi.Parameters)
    (B A : Finset V) (k : ℕ) :
    Parisi.PC.mgf p (fun x : B => if x.val ∈ A then k else 0) ≤
      Real.exp (2 * p.γ * (k:ℝ)^2 * (B.card:ℝ)) := by
  unfold Parisi.PC.mgf
  apply Real.exp_le_exp.mpr
  have hS : ∑ x : B, (((if x.val ∈ A then k else 0 : ℕ)) : ℝ)^2 ≤
      ∑ _x : B, (k:ℝ)^2 := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x.val ∈ A
    · simp [hx]
    · simp only [hx, ↓reduceIte, Nat.cast_zero]
      nlinarith [sq_nonneg (k:ℝ)]
  have hc : ∑ _x : B, (k:ℝ)^2 = (k:ℝ)^2 * (B.card:ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  have h2 : 0 ≤ 2 * p.γ := mul_nonneg (by norm_num) p.hγ.le
  calc 2 * p.γ * ∑ x : B, (((if x.val ∈ A then k else 0 : ℕ)) : ℝ)^2
      ≤ 2 * p.γ * ((k:ℝ)^2 * (B.card:ℝ)) :=
        mul_le_mul_of_nonneg_left (hS.trans hc.le) h2
    _ = 2 * p.γ * (k:ℝ)^2 * (B.card:ℝ) := by ring

public theorem PCFieldWord : Parisi.PCFieldWordStatement := by
  unfold Parisi.PCFieldWordStatement
  intro hI p d L B G hG hGi hG0 k A
  dsimp only
  obtain ⟨hint, hval⟩ :=
    hI p d L B G hG hGi (fun x : B => if x.val ∈ A then k else 0)
  have hfun : ∀ e, G e * (∏ x : B, if x.val ∈ A then Parisi.PC.field p B e x else 1) ^ k =
      G e * Parisi.PC.mono (fun x : B => if x.val ∈ A then k else 0)
        (Parisi.PC.field p B e) := fun e => by
    rw [chosen_prod_pow_eq]
  simp only [hfun]
  refine ⟨hint, ?_⟩
  rw [hval]
  have hm := chosen_mgf_le p B A k
  have hI0 : 0 ≤ ∫ e, G e ∂(Spatial.ambient d L) := integral_nonneg hG0
  nlinarith [mul_le_mul_of_nonneg_left hm hI0]

end Parisi.PinCoefficients.Proofs

module
public import Parisi.Concentration.Statements.Smoothing

namespace Parisi.Concentration.Proofs

open Parisi.Local

private theorem sqNorm_sub_le_card {I : Type} [Fintype I] (x y : I → ℝ) (d : ℝ)
    (h : dist x y ≤ d) :
    sqNorm (x - y) ≤ (Fintype.card I : ℝ) * d ^ 2 := by
  have hd : 0 ≤ d := le_trans dist_nonneg h
  have hc : ∀ i : I, (x - y) i ^ 2 ≤ d ^ 2 := by
    intro i
    have h1 : |x i - y i| ≤ d := by
      have h0 := dist_le_pi_dist x y i
      rw [Real.dist_eq] at h0
      exact h0.trans h
    rw [Pi.sub_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold sqNorm
  calc ∑ i, (x - y) i ^ 2 ≤ ∑ _i : I, d ^ 2 := Finset.sum_le_sum fun i _ => hc i
    _ = (Fintype.card I : ℝ) * d ^ 2 := by simp

private theorem card_sq_bound (N : ℕ) (L : ℝ) :
    L ^ 2 * (N : ℝ) ≤ (|L| * (N : ℝ) + 1) ^ 2 := by
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero N
  have h1 : L ^ 2 * (N : ℝ) ≤ L ^ 2 * (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hNN (sq_nonneg L)
  have h2 : (|L| * (N : ℝ) + 1) ^ 2 = |L| ^ 2 * (N : ℝ) ^ 2 + 2 * |L| * (N : ℝ) + 1 := by
    ring
  have h3 : 0 ≤ 2 * |L| * (N : ℝ) := by positivity
  rw [h2, sq_abs]
  linarith

private theorem lip_dist_le {I : Type} [Fintype I] (f : (I → ℝ) → ℝ) (L : ℝ)
    (hf : lip L f) (x y : I → ℝ) :
    dist (f x) (f y) ≤ (|L| * (Fintype.card I : ℝ) + 1) * dist x y := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have hs := sqNorm_sub_le_card x y (dist x y) le_rfl
  have hsq : (f x - f y) ^ 2 ≤ L ^ 2 * ((Fintype.card I : ℝ) * dist x y ^ 2) :=
    (hf x y).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg L))
  have key : (f x - f y) ^ 2 ≤ ((|L| * (Fintype.card I : ℝ) + 1) * dist x y) ^ 2 := by
    rw [mul_pow]
    calc (f x - f y) ^ 2 ≤ L ^ 2 * ((Fintype.card I : ℝ) * dist x y ^ 2) := hsq
      _ = (L ^ 2 * (Fintype.card I : ℝ)) * dist x y ^ 2 := by ring
      _ ≤ (|L| * (Fintype.card I : ℝ) + 1) ^ 2 * dist x y ^ 2 :=
          mul_le_mul_of_nonneg_right (card_sq_bound (Fintype.card I) L) (sq_nonneg _)
  have hC : 0 ≤ |L| * (Fintype.card I : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  exact abs_le_of_sq_le_sq key (mul_nonneg hC hd)

public theorem ConcUniform : Parisi.ConcUniformStatement := by
  unfold Parisi.ConcUniformStatement
  intro I hI f L hf
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hC : 0 < |L| * (Fintype.card I : ℝ) + 1 := by positivity
  refine ⟨ε / (|L| * (Fintype.card I : ℝ) + 1), div_pos hε hC, ?_⟩
  intro a b hab
  calc dist (f a) (f b)
      ≤ (|L| * (Fintype.card I : ℝ) + 1) * dist a b := lip_dist_le f L hf a b
    _ < (|L| * (Fintype.card I : ℝ) + 1) * (ε / (|L| * (Fintype.card I : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hab hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

end Parisi.Concentration.Proofs

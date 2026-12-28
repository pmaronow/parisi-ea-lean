module
public import Parisi.Factor.Statements.Field

namespace Parisi.Factor.Proofs

open Parisi Parisi.Local

private lemma faScale_sq_ge (p : Parameters) (C : Radius) :
    p.γ ≤ (max (Real.sqrt p.γ) (Real.sqrt (2 * p.t * C.val))) ^ 2 ∧
    2 * p.t * C.val ≤ (max (Real.sqrt p.γ) (Real.sqrt (2 * p.t * C.val))) ^ 2 := by
  have hC : 0 ≤ C.val := le_trans zero_le_one C.property
  have hB : 0 ≤ 2 * p.t * C.val := mul_nonneg (mul_nonneg (by norm_num) p.ht.le) hC
  constructor
  · calc p.γ = Real.sqrt p.γ ^ 2 := (Real.sq_sqrt p.hγ.le).symm
      _ ≤ (max (Real.sqrt p.γ) (Real.sqrt (2 * p.t * C.val))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  · calc 2 * p.t * C.val = Real.sqrt (2 * p.t * C.val) ^ 2 := (Real.sq_sqrt hB).symm
      _ ≤ (max (Real.sqrt p.γ) (Real.sqrt (2 * p.t * C.val))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2

private lemma sqNorm_split {V : Type} [Fintype V] [DecidableEq V]
    (z : Features V → ℝ) :
    sqNorm z = (∑ i : V, z (Sum.inl i) ^ 2) + ∑ e : Edge V, z (Sum.inr e) ^ 2 := by
  unfold sqNorm
  rw [Fintype.sum_sum_type]

public theorem faBlockScale : Parisi.faBlockScaleStatement := by
  unfold Parisi.faBlockScaleStatement
  intro V _ _ p C M z b hb
  have hA : 0 ≤ ∑ i : V, z (Sum.inl i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ e : Edge V, z (Sum.inr e) ^ 2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  obtain ⟨hγR, hBR⟩ := faScale_sq_ge p C
  have hscale : faScale p C M ^ 2 =
      M ^ 2 * (max (Real.sqrt p.γ) (Real.sqrt (2 * p.t * C.val))) ^ 2 := by
    unfold faScale
    rw [mul_pow]
  have h1 : p.γ * (∑ i : V, z (Sum.inl i) ^ 2) + b ≤
      (max (Real.sqrt p.γ) (Real.sqrt (2 * p.t * C.val))) ^ 2 *
        ((∑ i : V, z (Sum.inl i) ^ 2) + ∑ e : Edge V, z (Sum.inr e) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hγR hA, mul_le_mul_of_nonneg_right hBR hB]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
  rw [hscale, sqNorm_split z]
  nlinarith [h2]

end Parisi.Factor.Proofs

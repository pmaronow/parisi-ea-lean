module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

private lemma sr_weight_sum (q : ℕ) (hq : 0 < q) :
    ∑ _r ∈ Finset.range q, (q : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')

private lemma sr_amgm (q : ℕ) (hq : 0 < q) (u : ℕ → ℝ) :
    ∏ r ∈ Finset.range q, |u r| ≤ (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, |u r| ^ q := by
  have h : ∏ r ∈ Finset.range q, (|u r| ^ q) ^ ((q : ℝ)⁻¹) ≤
      ∑ r ∈ Finset.range q, (q : ℝ)⁻¹ * |u r| ^ q :=
    Real.geom_mean_le_arith_mean_weighted (Finset.range q) (fun _ => (q : ℝ)⁻¹)
      (fun r => |u r| ^ q) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
      (sr_weight_sum q hq) (fun r _ => pow_nonneg (abs_nonneg _) q)
  have hprod : ∏ r ∈ Finset.range q, (|u r| ^ q) ^ ((q : ℝ)⁻¹) =
      ∏ r ∈ Finset.range q, |u r| :=
    Finset.prod_congr rfl (fun r _ => Real.pow_rpow_inv_natCast (abs_nonneg _) hq.ne')
  calc ∏ r ∈ Finset.range q, |u r|
      = ∏ r ∈ Finset.range q, (|u r| ^ q) ^ ((q : ℝ)⁻¹) := hprod.symm
    _ ≤ ∑ r ∈ Finset.range q, (q : ℝ)⁻¹ * |u r| ^ q := h
    _ = (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, |u r| ^ q := by rw [Finset.mul_sum]

private lemma sr_pointwise (A : Type) (q : ℕ) (hq : 0 < q) (w : A → ℝ) (v : ℕ → A → ℝ)
    (hw : ∀ z, 0 ≤ w z) (z : A) :
    w z * ∏ r ∈ Finset.range q, |v r z| ≤
      (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, w z * |v r z| ^ q := by
  have h1 : ∏ r ∈ Finset.range q, |v r z| ≤
      (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, |v r z| ^ q := sr_amgm q hq (fun r => v r z)
  calc w z * ∏ r ∈ Finset.range q, |v r z|
      ≤ w z * ((q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, |v r z| ^ q) :=
        mul_le_mul_of_nonneg_left h1 (hw z)
    _ = (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, w z * |v r z| ^ q := by
        rw [← Finset.mul_sum]
        ring

public theorem SRScoreMean : Parisi.SRScoreMeanStatement := by
  intro A _ q w v B hq hw hB
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  calc ∑ z, w z * ∏ r ∈ Finset.range q, |v r z|
      ≤ ∑ z, (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, w z * |v r z| ^ q :=
        Finset.sum_le_sum fun z _ => sr_pointwise A q hq w v hw z
    _ = (q : ℝ)⁻¹ * ∑ z, ∑ r ∈ Finset.range q, w z * |v r z| ^ q := by
        rw [Finset.mul_sum]
    _ = (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, ∑ z, w z * |v r z| ^ q := by
        rw [Finset.sum_comm]
    _ ≤ (q : ℝ)⁻¹ * ∑ _r ∈ Finset.range q, B :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r hr => hB r (Finset.mem_range.mp hr))
          (inv_nonneg.mpr (Nat.cast_nonneg q))
    _ = B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hq0, one_mul]

end Parisi.SwapRemainder.Proofs

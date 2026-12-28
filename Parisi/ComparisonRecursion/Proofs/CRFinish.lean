module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial

private theorem core_bound (x M K w G D : ℝ) (hx : 1 ≤ x) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hw : 0 ≤ w) (hG : 0 ≤ G) (hD : 0 ≤ D) :
    (x ^ (K / M)) ^ (10:ℕ) * (w * G + x ^ (K - M / 2) + D / x) ≤
      x ^ (11 * K / M) * w * G + x ^ (11 * K - M / 2) + x ^ (-1 + 11 * K / M) * D := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 ≤ K / M := div_nonneg hK (by linarith)
  have haK : K / M ≤ K := div_le_self hK hM
  have e11 : 11 * K / M = K / M * 11 := by ring
  have hT : (x ^ (K / M)) ^ (10:ℕ) = x ^ (K / M * 10) := by
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  rw [hT, mul_add, mul_add]
  have t1 : x ^ (K / M * 10) * (w * G) ≤ x ^ (11 * K / M) * w * G := by
    have h1 : x ^ (K / M * 10) ≤ x ^ (11 * K / M) :=
      Real.rpow_le_rpow_of_exponent_le hx (by rw [e11]; linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hw hG)
    linarith [h2]
  have t2 : x ^ (K / M * 10) * x ^ (K - M / 2) ≤ x ^ (11 * K - M / 2) := by
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith [haK]
  have t3 : x ^ (K / M * 10) * (D / x) ≤ x ^ (-1 + 11 * K / M) * D := by
    have e3 : x ^ (K / M * 10) * (D / x) = D * x ^ (K / M * 10 + -1) := by
      rw [Real.rpow_add hx0, Real.rpow_neg_one]
      ring
    have h3 : x ^ (K / M * 10 + -1) ≤ x ^ (-1 + 11 * K / M) :=
      Real.rpow_le_rpow_of_exponent_le hx (by rw [e11]; linarith)
    rw [e3]
    have h4 := mul_le_mul_of_nonneg_left h3 hD
    linarith [h4]
  linarith [t1, t2, t3]

public theorem CRFinish : Parisi.CRFinishStatement := by
  unfold Parisi.CRFinishStatement
  intro p d L B c K w' m n v R hB hm hK hw
  obtain ⟨hf, -⟩ := hB.sup B
  have hx : (1:ℝ) ≤ (d.val : ℝ) := by
    have h1 : 1 ≤ d.val := d.pos
    exact_mod_cast h1
  have hM : (1:ℝ) ≤ (m:ℝ) := by
    have h4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  have hG : 0 ≤ gSum p d L := by
    unfold gSum
    exact add_nonneg (hB.grad _) (hB.grad _)
  have hD : 0 ≤ discrepancy p B (enlarge c m n) (enlarge c m v) (growRadius c m R) :=
    (hf (enlarge c m n) (enlarge c m v) (growRadius c m R)).2.1
  unfold budget crCharge comparisonRHS crH
  exact core_bound (d.val : ℝ) (m:ℝ) K w' (gSum p d L)
    (discrepancy p B (enlarge c m n) (enlarge c m v) (growRadius c m R))
    hx hM (by linarith) hw hG hD

end Parisi.ComparisonRecursion.Proofs

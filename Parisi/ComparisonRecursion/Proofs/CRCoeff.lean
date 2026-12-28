module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open Finset

private theorem crAbs_lt (p : Parameters) (k i j : ℕ) (hi : i < k) :
    |crCoeff p k (i, j)| = p.t := by
  have h : crCoeff p k (i, j) = -p.t := by simp [crCoeff, hi]
  rw [h, abs_neg, abs_of_pos p.ht]

private theorem crRow_lt (p : Parameters) (k i : ℕ) (hi : i < k) :
    ∑ j ∈ range i, |crCoeff p k (i, j)| = (i : ℝ) * p.t := by
  rw [Finset.sum_congr rfl (fun j _ => crAbs_lt p k i j hi)]
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem crAbs_k (p : Parameters) (k j : ℕ) :
    |crCoeff p k (k, j)| = p.t * k := by
  have h0 : (0:ℝ) ≤ p.t * (k:ℝ) := mul_nonneg p.ht.le (Nat.cast_nonneg k)
  have h : crCoeff p k (k, j) = p.t * k := by simp [crCoeff]
  rw [h, abs_of_nonneg h0]

private theorem crRow_k (p : Parameters) (k : ℕ) :
    ∑ j ∈ range k, |crCoeff p k (k, j)| = (k : ℝ) * (p.t * k) := by
  rw [Finset.sum_congr rfl (fun j _ => crAbs_k p k j)]
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem crAbs_zero (p : Parameters) (k j : ℕ) (hj : j < k) :
    |crCoeff p k (k + 1, j)| = 0 := by
  have h1 : ¬ (k + 1 < k) := by omega
  have h2 : ¬ (k + 1 = k) := by omega
  have h3 : ¬ (j = k) := by omega
  have h : crCoeff p k (k + 1, j) = 0 := by simp [crCoeff, h1, h3]
  rw [h, abs_zero]

private theorem crRow_succ (p : Parameters) (k : ℕ) :
    ∑ j ∈ range (k + 1), |crCoeff p k (k + 1, j)|
      = p.t * (((k + 1).choose 2 : ℕ) : ℝ) := by
  have hz : ∑ j ∈ range k, |crCoeff p k (k + 1, j)| = 0 :=
    Finset.sum_eq_zero (fun j hj => crAbs_zero p k j (Finset.mem_range.mp hj))
  have h1 : ¬ (k + 1 < k) := by omega
  have h2 : ¬ (k + 1 = k) := by omega
  have hC0 : (0:ℝ) ≤ p.t * (((k + 1).choose 2 : ℕ) : ℝ) :=
    mul_nonneg p.ht.le (Nat.cast_nonneg _)
  have hl : crCoeff p k (k + 1, k) = -p.t * (((k + 1).choose 2 : ℕ) : ℝ) := by
    simp [crCoeff, h1]
  rw [Finset.sum_range_succ, hz, zero_add, hl, neg_mul, abs_neg, abs_of_nonneg hC0]

private theorem crChoose_le (k : ℕ) :
    (((k + 1).choose 2 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) := by
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  rw [Nat.cast_choose_two]
  push_cast
  nlinarith [mul_nonneg hk0 hk0]

private theorem crOlder_le (p : Parameters) (k : ℕ) :
    ∑ i ∈ range k, (i : ℝ) * p.t ≤ (k : ℝ) * ((k : ℝ) * p.t) := by
  calc ∑ i ∈ range k, (i : ℝ) * p.t ≤ ∑ i ∈ range k, (k : ℝ) * p.t :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.mem_range.mp hi).le) p.ht.le)
    _ = (k : ℝ) * ((k : ℝ) * p.t) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

public theorem CRCoeff : Parisi.CRCoeffStatement := by
  unfold Parisi.CRCoeffStatement
  intro hpair
  unfold Parisi.CRPairSumStatement at hpair
  intro p n m k hk
  rw [hpair]
  rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [Finset.sum_congr rfl (fun i hi => crRow_lt p k i (Finset.mem_range.mp hi))]
  rw [crRow_k p k, crRow_succ p k]
  have hkR : (k : ℝ) ≤ (n : ℝ) + 4 * (m : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hA := crOlder_le p k
  have hC := crChoose_le k
  unfold crM
  have hM : (k : ℝ) + 1 ≤ (n : ℝ) + 4 * (m : ℝ) + 1 := by linarith
  have hkM : (k : ℝ) ≤ (n : ℝ) + 4 * (m : ℝ) + 1 := by linarith
  have hk2 : (k : ℝ) * k ≤ ((n : ℝ) + 4 * m + 1) * ((n : ℝ) + 4 * m + 1) :=
    mul_le_mul hkM hkM hk0 (by linarith)
  have hk12 : ((k : ℝ) + 1) * ((k : ℝ) + 1)
      ≤ ((n : ℝ) + 4 * m + 1) * ((n : ℝ) + 4 * m + 1) :=
    mul_le_mul hM hM (by linarith) (by linarith)
  have hM2 : 0 ≤ ((n : ℝ) + 4 * m + 1) * ((n : ℝ) + 4 * m + 1) := mul_self_nonneg _
  have h1 : p.t * (((k + 1).choose 2 : ℕ) : ℝ)
      ≤ p.t * (((n : ℝ) + 4 * m + 1) * ((n : ℝ) + 4 * m + 1)) :=
    mul_le_mul_of_nonneg_left (le_trans hC hk12) p.ht.le
  have h2 : p.t * ((k : ℝ) * k)
      ≤ p.t * (((n : ℝ) + 4 * m + 1) * ((n : ℝ) + 4 * m + 1)) :=
    mul_le_mul_of_nonneg_left hk2 p.ht.le
  have h3 : 0 ≤ p.t * (((n : ℝ) + 4 * m + 1) * ((n : ℝ) + 4 * m + 1)) :=
    mul_nonneg p.ht.le hM2
  nlinarith [hA, h1, h2, h3, hM2]

end Parisi.ComparisonRecursion.Proofs

module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open Parisi

private theorem crCoeff_lt_row (p : Parameters) (k i j : ℕ) (h : i < k) :
    crCoeff p k (i, j) = -p.t := by
  simp [crCoeff, h]

private theorem crCoeff_row_self (p : Parameters) (k j : ℕ) :
    crCoeff p k (k, j) = p.t * k := by
  simp [crCoeff]

private theorem crCoeff_succ_ne (p : Parameters) (k j : ℕ) (hj : j < k) :
    crCoeff p k (k + 1, j) = 0 := by
  have h1 : ¬ (k + 1 < k) := by omega
  have h3 : j ≠ k := by omega
  simp [crCoeff, h1, h3]

private theorem crCoeff_succ_self (p : Parameters) (k : ℕ) :
    crCoeff p k (k + 1, k) = -p.t * ((k + 1).choose 2 : ℝ) := by
  have h1 : ¬ (k + 1 < k) := by omega
  simp [crCoeff, h1]

private theorem sum_range_split (k : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range i, g i j
      = (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, g i j)
        + ∑ j ∈ Finset.range k, g k j
        + (∑ j ∈ Finset.range k, g (k + 1) j + g (k + 1) k) := by
  simp only [Finset.sum_range_succ]

private theorem crScore_expand (p : Parameters) (k : ℕ) (G : ℕ → ℕ → ℝ) :
    p.t * ((∑ c ∈ Finset.range k, ∑ a ∈ Finset.range c, -G a c)
        - (k : ℝ) * (∑ a ∈ Finset.range k, -G a k)
        + ((k + 1).choose 2 : ℝ) * -G k (k + 1))
      = ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range i, crCoeff p k (i, j) * G j i := by
  rw [sum_range_split k]
  have hA : ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, crCoeff p k (i, j) * G j i
      = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, (-p.t) * G j i := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [crCoeff_lt_row p k i j (Finset.mem_range.mp hi)]
  have hB : ∑ j ∈ Finset.range k, crCoeff p k (k, j) * G j k
      = ∑ j ∈ Finset.range k, (p.t * k) * G j k := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [crCoeff_row_self p k j]
  have hC : ∑ j ∈ Finset.range k, crCoeff p k (k + 1, j) * G j (k + 1) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [crCoeff_succ_ne p k j (Finset.mem_range.mp hj), zero_mul]
  rw [hA, hB, hC, crCoeff_succ_self p k]
  have e1 : p.t * ∑ c ∈ Finset.range k, ∑ a ∈ Finset.range c, -G a c
      = ∑ c ∈ Finset.range k, ∑ a ∈ Finset.range c, (-p.t) * G a c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have e2 : ∑ a ∈ Finset.range k, (p.t * k) * G a k
      = -(p.t * ((k : ℝ) * ∑ a ∈ Finset.range k, -G a k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  linear_combination e1 - e2

public theorem CRScoreIdentity : Parisi.CRScoreIdentityStatement := by
  unfold Parisi.CRScoreIdentityStatement
  intro hpair p d L k b s σ
  rw [hpair (k + 2)]
  exact crScore_expand p k (fun a c => Parisi.Spatial.phiDiff s a c σ b * Parisi.Spatial.row s a c σ b)

end Parisi.ComparisonRecursion.Proofs

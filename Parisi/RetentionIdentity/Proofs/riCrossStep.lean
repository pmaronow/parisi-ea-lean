module
public import Parisi.RetentionIdentity.Statements.Statistics

namespace Parisi.RetentionIdentity.Proofs

open Parisi

private theorem riCross_zero {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V)
    (x : V → ℝ) (j k : V) (hxj : x j = 0 ∨ x k = 0) :
    (∑ s, riMark a i s * (x j * riBit s j / a) * (x k * riBit s k / a)) =
      x j * x k + if j = k then (1 - a) / a * x j ^ 2 else 0 := by
  have hz : x j * x k = 0 := by
    rcases hxj with h | h <;> simp [h]
  have hsum : (∑ s, riMark a i s * (x j * riBit s j / a) * (x k * riBit s k / a)) = 0 := by
    rcases hxj with h | h <;> simp [h]
  rw [hsum, hz, zero_add]
  by_cases hjk : j = k
  · subst hjk
    rcases hxj with h | h <;> simp [h]
  · simp [hjk]

private theorem riCross_term {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (ha : 0 < a)
    (i j k : V) (x : V → ℝ)
    (h2 : ∑ s, riMark a i s * riBit s j * riBit s k = if j = k then a else a ^ 2) :
    (∑ s, riMark a i s * (x j * riBit s j / a) * (x k * riBit s k / a)) =
      x j * x k + if j = k then (1 - a) / a * x j ^ 2 else 0 := by
  have ha0 : a ≠ 0 := ha.ne'
  have hexp : (∑ s, riMark a i s * (x j * riBit s j / a) * (x k * riBit s k / a)) =
      x j * x k / a ^ 2 * ∑ s, riMark a i s * riBit s j * riBit s k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hexp, h2]
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have hsq : a ^ 2 * (a ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 ha0)
  split_ifs with hjk
  · have hkj : x k = x j := by rw [hjk]
    rw [hkj]
    linear_combination (x j * x j * (a⁻¹ + 1)) * hinv
  · linear_combination (x j * x k) * hsq

public theorem riCrossStep : Parisi.riCrossStepStatement := by
  unfold Parisi.riCrossStepStatement Parisi.riCrossStatement
  intro h2 V _ _ a ha i x hi j k
  by_cases hj : j = i
  · exact riCross_zero a i x j k (Or.inl (by rw [hj]; exact hi))
  by_cases hk : k = i
  · exact riCross_zero a i x j k (Or.inr (by rw [hk]; exact hi))
  exact riCross_term a ha i j k x (h2 V a ha i j k hj hk)

end Parisi.RetentionIdentity.Proofs

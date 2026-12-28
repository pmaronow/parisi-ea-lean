module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

open Parisi

private lemma tayJC_one_le (t : ℝ) (ht : 0 < t) : 1 ≤ tayJC t := by
  unfold tayJC
  linarith

private lemma two_t_sq_le (t K r : ℝ) (ht : 0 < t)
    (hr0 : 0 ≤ r) (hr : r ≤ 4 * K) :
    2 * t * r ^ 2 ≤ (tayJC t * K) ^ 2 := by
  have h1 : r ^ 2 ≤ (4 * K) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h2 : 2 * t * r ^ 2 ≤ 2 * t * (4 * K) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 0 ≤ K ^ 2 * (1 + 2 * t + 4 * t ^ 2) := by positivity
  unfold tayJC
  nlinarith [h2, h3]

private lemma two_mul_le_sq_of_le (X m : ℝ) (hm : 4 ≤ m) (hX : m ≤ X) :
    2 * m ≤ X ^ 2 := by
  have hX0 : 0 ≤ X := by linarith
  have h4 : 0 ≤ X * (X - 4) := mul_nonneg hX0 (by linarith)
  nlinarith [h4]

public theorem TayJEnvelope : Parisi.TayJEnvelopeStatement := by
  unfold Parisi.TayJEnvelopeStatement
  intro t ht
  have hC : 1 ≤ tayJC t := tayJC_one_le t ht
  refine ⟨hC, ?_⟩
  intro m n hm hn
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hK : (m : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left m n
  have hK0 : (0 : ℝ) ≤ ((n + m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmle : (m : ℝ) ≤ tayJC t * ((n + m : ℕ) : ℝ) :=
    le_trans hK (le_mul_of_one_le_left hK0 hC)
  refine ⟨?_, ?_⟩
  · unfold tayJH
    have h2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [h2]
    exact two_mul_le_sq_of_le _ _ hm4 hmle
  · intro r hr
    unfold tayJH
    have hr4 : r ≤ 4 * (n + m) := by omega
    have hrR : (r : ℝ) ≤ 4 * ((n + m : ℕ) : ℝ) := by exact_mod_cast hr4
    exact two_t_sq_le t _ _ ht (Nat.cast_nonneg r) hrR

end Parisi.TaylorExpansion.Proofs

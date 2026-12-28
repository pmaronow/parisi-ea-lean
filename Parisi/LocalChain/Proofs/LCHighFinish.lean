module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

private lemma lcHigh_rpow_eq (d : ℕ) (m : ℕ) :
    Real.rpow (d : ℝ) (-(m : ℝ)) = (1 / (d : ℝ)) ^ m := by
  show (d : ℝ) ^ (-(m : ℝ)) = (1 / (d : ℝ)) ^ m
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div, inv_pow]

private lemma lcHigh_linear (h : ℕ) (A a b : ℝ) (ha : 0 ≤ a)
    (hA : A ≤ (h : ℝ) * (a + b) + b) :
    A ≤ (1 + (h : ℝ)) * (a + b) := by
  nlinarith [ha, hA]

private lemma lcHigh_bound (h : ℕ) (A a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA0 : 0 ≤ A)
    (hA : A ≤ (h : ℝ) * (a + b) + b) (m : ℕ) :
    A ^ m ≤ (2 * (1 + (h : ℝ))) ^ m * (b ^ m + a ^ m) := by
  have hL := lcHigh_linear h A a b ha hA
  have hc : 0 ≤ 1 + (h : ℝ) := by positivity
  have hK : 0 ≤ 2 * (1 + (h : ℝ)) := by positivity
  rcases le_total a b with hab | hab
  ·
    have h1 : (1 + (h : ℝ)) * (a + b) ≤ (1 + (h : ℝ)) * (2 * b) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    have hX : A ≤ 2 * (1 + (h : ℝ)) * b := by
      calc A ≤ (1 + (h : ℝ)) * (a + b) := hL
        _ ≤ (1 + (h : ℝ)) * (2 * b) := h1
        _ = 2 * (1 + (h : ℝ)) * b := by ring
    calc A ^ m ≤ (2 * (1 + (h : ℝ)) * b) ^ m := pow_le_pow_left₀ hA0 hX m
      _ = (2 * (1 + (h : ℝ))) ^ m * b ^ m := mul_pow _ _ _
      _ ≤ (2 * (1 + (h : ℝ))) ^ m * (b ^ m + a ^ m) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ha m]) (pow_nonneg hK m)
  ·
    have h1 : (1 + (h : ℝ)) * (a + b) ≤ (1 + (h : ℝ)) * (2 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    have hX : A ≤ 2 * (1 + (h : ℝ)) * a := by
      calc A ≤ (1 + (h : ℝ)) * (a + b) := hL
        _ ≤ (1 + (h : ℝ)) * (2 * a) := h1
        _ = 2 * (1 + (h : ℝ)) * a := by ring
    calc A ^ m ≤ (2 * (1 + (h : ℝ)) * a) ^ m := pow_le_pow_left₀ hA0 hX m
      _ = (2 * (1 + (h : ℝ))) ^ m * a ^ m := mul_pow _ _ _
      _ ≤ (2 * (1 + (h : ℝ))) ^ m * (b ^ m + a ^ m) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hb m]) (pow_nonneg hK m)

public theorem LCHighFinish : Parisi.LCHighFinishStatement := by
  intro d m h A a hA0 ha hA
  have hb : 0 ≤ 1 / (d.val : ℝ) := by positivity
  rw [lcHigh_rpow_eq (d.val) m]
  exact lcHigh_bound h A a (1 / (d.val : ℝ)) ha hb hA0 hA m

end Parisi.LocalChain.Proofs

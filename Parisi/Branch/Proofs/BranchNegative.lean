module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

private lemma lower_bound (n : ℕ) (s m T P : ℝ) (hs : 0 ≤ s) (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hP : 1 + s * T ≤ P) (hInv : 1 - (n : ℝ) * (s * m) ≤ ((1 + s * m) ^ n)⁻¹) :
    -((n : ℝ) * (s * m) * s * T) ≤ P / (1 + s * m) ^ n - 1 - s * (T - (n : ℝ) * m) := by
  have hsm : 0 ≤ s * m := mul_nonneg hs hm
  have hA : 0 < (1 + s * m) ^ n := pow_pos (by linarith) n
  have hInv0 : 0 ≤ ((1 + s * m) ^ n)⁻¹ := inv_nonneg.mpr hA.le
  have hsT : 0 ≤ 1 + s * T := by
    have := mul_nonneg hs hT
    linarith
  have h1 : (1 + s * T) * ((1 + s * m) ^ n)⁻¹ ≤ P * ((1 + s * m) ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_right hP hInv0
  have h2 : (1 + s * T) * (1 - (n : ℝ) * (s * m)) ≤ (1 + s * T) * ((1 + s * m) ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_left hInv hsT
  have h3 : P / (1 + s * m) ^ n = P * ((1 + s * m) ^ n)⁻¹ := div_eq_mul_inv _ _
  rw [h3]
  nlinarith [h1, h2]

private lemma abs_bound_of_lower (r X : ℝ) (hX : 0 ≤ X) (h : -X ≤ r) :
    |r| ≤ r + 2 * X := by
  rw [abs_le]
  constructor <;> linarith

public theorem BranchNegative : Parisi.BranchNegativeStatement := by
  intro n s m T P hs hm hT hP hInv
  have hsm : 0 ≤ s * m := mul_nonneg hs hm
  have hX : 0 ≤ (n : ℝ) * (s * m) * s * T :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hsm) hs) hT
  have hb := lower_bound n s m T P hs hm hT hP hInv
  have h := abs_bound_of_lower (P / (1 + s * m) ^ n - 1 - s * (T - (n : ℝ) * m))
    ((n : ℝ) * (s * m) * s * T) hX hb
  show |P / (1 + s * m) ^ n - 1 - s * (T - (n : ℝ) * m)| ≤
    (P / (1 + s * m) ^ n - 1 - s * (T - (n : ℝ) * m)) + 2 * (n : ℝ) * (s * m) * s * T
  have e : 2 * (n : ℝ) * (s * m) * s * T = 2 * ((n : ℝ) * (s * m) * s * T) := by ring
  rw [e]
  exact h

end Parisi.Branch.Proofs

module
public import Parisi.StarGeometry.Statements.Rates

namespace Parisi.StarGeometry.Proofs

private theorem two_pow_eq_exp_mul_log (k : ℕ) :
    (2:ℝ)^k = Real.exp ((k:ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem log_two_le_one' : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

private theorem exponent_bound (C D b t : ℝ) (k : ℕ)
    (hC : 0 < C) (hD : 1 ≤ D) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hk : (k:ℝ) ≤ b^2 + 2*t) :
    (k:ℝ) * Real.log 2 + C * (b^3 + (b^2 + (k:ℝ))*D)
      ≤ 2*(C+1)*(b^3 + (b^2+t)*D) := by
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hb2 : (0:ℝ) ≤ b^2 := sq_nonneg b
  have hb3 : (0:ℝ) ≤ b^3 := pow_nonneg hb 3
  have hbt : (0:ℝ) ≤ b^2 + t := add_nonneg hb2 ht

  have hX : b^3 + (b^2 + (k:ℝ))*D ≤ 2*(b^3 + (b^2+t)*D) := by
    have h1 : (k:ℝ)*D ≤ (b^2+2*t)*D := mul_le_mul_of_nonneg_right hk hD0
    nlinarith

  have hk2 : (k:ℝ) ≤ 2*(b^3 + (b^2+t)*D) := by
    have h2 : b^2 + 2*t ≤ 2*(b^2+t) := by linarith
    have h3 : (b^2+t) ≤ (b^2+t)*D := by
      nlinarith [mul_nonneg hbt (sub_nonneg.mpr hD)]
    nlinarith

  have hlog : (k:ℝ) * Real.log 2 ≤ (k:ℝ) :=
    mul_le_of_le_one_right hk0 log_two_le_one'

  have hCX : C * (b^3 + (b^2 + (k:ℝ))*D) ≤ C * (2*(b^3 + (b^2+t)*D)) :=
    mul_le_mul_of_nonneg_left hX hC.le
  nlinarith

public theorem sgAbsorb : Parisi.sgAbsorbStatement := by
  unfold Parisi.sgAbsorbStatement
  intro C D b t k hC hD hb ht hk
  unfold Parisi.sgRate
  have hexp := exponent_bound C D b t k hC hD hb ht hk
  rw [two_pow_eq_exp_mul_log k, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end Parisi.StarGeometry.Proofs

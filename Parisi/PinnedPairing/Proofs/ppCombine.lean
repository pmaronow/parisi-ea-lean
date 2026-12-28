module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

open Parisi

private lemma pp_twentyTwo_le (m : ℕ) (hm : 4 ≤ m) :
    (22:ℝ) ≤ Real.exp (4 * (m:ℝ)^5) := by
  have h4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have h5 : (4:ℝ)^5 ≤ (m:ℝ)^5 := pow_le_pow_left₀ (by norm_num) h4 5
  have h1 : (22:ℝ) ≤ 4 * (m:ℝ)^5 + 1 := by norm_num at h5 ⊢; linarith
  linarith [Real.add_one_le_exp (4 * (m:ℝ)^5)]

private lemma pp_exponent_le (A m : ℕ) (C H : ℝ) (hm : 4 ≤ m) (hC : 0 < C) :
    4 * (m:ℝ)^5 + (C * ((A:ℝ)+3) * (m:ℝ)^4 + ((A:ℝ)+2) * (m:ℝ)^3 + 2 * H * (m:ℝ)^5)
      ≤ ppExponent A C H * (m:ℝ)^5 := by
  have h1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h4 : (m:ℝ)^4 ≤ (m:ℝ)^5 := pow_le_pow_right₀ h1 (by norm_num)
  have h3 : (m:ℝ)^3 ≤ (m:ℝ)^5 := pow_le_pow_right₀ h1 (by norm_num)
  have hc : 0 ≤ C * ((A:ℝ)+3) := mul_nonneg hC.le (by positivity)
  have hA : 0 ≤ (A:ℝ)+2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left h4 hc
  have t2 := mul_le_mul_of_nonneg_left h3 hA
  unfold ppExponent
  nlinarith [t1, t2]

public theorem ppCombine : Parisi.ppCombineStatement := by
  unfold Parisi.ppCombineStatement
  intro A m C H X P x y t hm hC hX hP hx0 hx hy ht
  have hP0 : 0 ≤ P := by linarith

  have hU : 0 ≤ 11 * Real.exp (((A:ℝ)+2) * (m:ℝ)^3) * Real.exp (2 * H * (m:ℝ)^5) * X :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (Real.exp_pos _).le) hX
  have hxy : x * y ≤ x * (11 * Real.exp (((A:ℝ)+2) * (m:ℝ)^3)
      * Real.exp (2 * H * (m:ℝ)^5) * X) :=
    mul_le_mul_of_nonneg_left hy hx0
  have hxU : x * (11 * Real.exp (((A:ℝ)+2) * (m:ℝ)^3)
      * Real.exp (2 * H * (m:ℝ)^5) * X) ≤
      (Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4) * P) *
        (11 * Real.exp (((A:ℝ)+2) * (m:ℝ)^3) * Real.exp (2 * H * (m:ℝ)^5) * X) :=
    mul_le_mul_of_nonneg_right hx hU
  have hbound : t ≤ 2 * ((Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4) * P) *
      (11 * Real.exp (((A:ℝ)+2) * (m:ℝ)^3) * Real.exp (2 * H * (m:ℝ)^5) * X)) := by
    linarith

  have hEq : 2 * ((Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4) * P) *
      (11 * Real.exp (((A:ℝ)+2) * (m:ℝ)^3) * Real.exp (2 * H * (m:ℝ)^5) * X)) =
      22 * Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4 + ((A:ℝ)+2) * (m:ℝ)^3 + 2 * H * (m:ℝ)^5)
        * P * X := by
    rw [Real.exp_add, Real.exp_add]
    ring

  have h22 : 22 * Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4 + ((A:ℝ)+2) * (m:ℝ)^3
      + 2 * H * (m:ℝ)^5) ≤ Real.exp (ppExponent A C H * (m:ℝ)^5) := by
    calc 22 * Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4 + ((A:ℝ)+2) * (m:ℝ)^3
          + 2 * H * (m:ℝ)^5)
        ≤ Real.exp (4 * (m:ℝ)^5) * Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4
          + ((A:ℝ)+2) * (m:ℝ)^3 + 2 * H * (m:ℝ)^5) :=
          mul_le_mul_of_nonneg_right (pp_twentyTwo_le m hm) (Real.exp_pos _).le
      _ = Real.exp (4 * (m:ℝ)^5 + (C * ((A:ℝ)+3) * (m:ℝ)^4 + ((A:ℝ)+2) * (m:ℝ)^3
          + 2 * H * (m:ℝ)^5)) := by
          rw [Real.exp_add (4 * (m:ℝ)^5)]
      _ ≤ Real.exp (ppExponent A C H * (m:ℝ)^5) :=
          Real.exp_le_exp.mpr (pp_exponent_le A m C H hm hC)
  calc t ≤ 2 * ((Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4) * P) *
      (11 * Real.exp (((A:ℝ)+2) * (m:ℝ)^3) * Real.exp (2 * H * (m:ℝ)^5) * X)) := hbound
    _ = 22 * Real.exp (C * ((A:ℝ)+3) * (m:ℝ)^4 + ((A:ℝ)+2) * (m:ℝ)^3
          + 2 * H * (m:ℝ)^5) * P * X := hEq
    _ ≤ Real.exp (ppExponent A C H * (m:ℝ)^5) * P * X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h22 hP0) hX

end Parisi.PinnedPairing.Proofs

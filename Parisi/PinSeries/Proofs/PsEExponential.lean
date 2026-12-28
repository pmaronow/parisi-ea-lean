module
public import Parisi.PinSeries.Statements.Expansion

namespace Parisi.PinSeries.Proofs

private theorem fail_power_le_exp (a : ℝ) (k : ℕ) (ha1 : a ≤ 1) :
    (1 - a) ^ k ≤ Real.exp ((k : ℝ) * (-a)) := by
  have h1 : 0 ≤ 1 - a := by linarith
  have hle : 1 - a ≤ Real.exp (-a) := by
    have := Real.add_one_le_exp (-a)
    linarith
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ h1 hle k

private theorem success_power_le_exp (a q : ℝ) (k : ℕ) (ha : 0 < a) (hq : 1 ≤ q) :
    (((1 + (k : ℝ)) * a) / q) ^ q ≤
      Real.exp ((((1 + (k : ℝ)) * a) / q - 1) * q) := by
  have hq0 : 0 < q := by linarith
  have hz : 0 ≤ ((1 + (k : ℝ)) * a) / q := by
    apply div_nonneg
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    · exact hq0.le
  have hzle : ((1 + (k : ℝ)) * a) / q ≤ Real.exp (((1 + (k : ℝ)) * a) / q - 1) := by
    have := Real.add_one_le_exp (((1 + (k : ℝ)) * a) / q - 1)
    linarith
  calc (((1 + (k : ℝ)) * a) / q) ^ q
      ≤ (Real.exp (((1 + (k : ℝ)) * a) / q - 1)) ^ q :=
        Real.rpow_le_rpow hz hzle hq0.le
    _ = Real.exp ((((1 + (k : ℝ)) * a) / q - 1) * q) :=
        (Real.exp_mul _ _).symm

private theorem exponent_sum (a q : ℝ) (k : ℕ) (hq : 1 ≤ q) :
    (k : ℝ) * (-a) + ((((1 + (k : ℝ)) * a) / q) - 1) * q = a - q := by
  have hq0 : 0 < q := by linarith
  have hzq : (((1 + (k : ℝ)) * a) / q) * q = (1 + (k : ℝ)) * a :=
    div_mul_cancel₀ _ hq0.ne'
  linear_combination hzq

private theorem exponential_bound (a q : ℝ) (k : ℕ) (ha : 0 < a) (ha1 : a ≤ 1) (hq : 1 ≤ q) :
    (1 - a) ^ k * Real.rpow (((1 + (k : ℝ)) * a) / q) q ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have hz : 0 ≤ ((1 + (k : ℝ)) * a) / q := by
    apply div_nonneg
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact mul_nonneg (by linarith) ha.le
    · exact hq0.le
  have hA := fail_power_le_exp a k ha1
  have hB := success_power_le_exp a q k ha hq
  calc (1 - a) ^ k * Real.rpow (((1 + (k : ℝ)) * a) / q) q
      ≤ Real.exp ((k : ℝ) * (-a)) *
          Real.exp ((((1 + (k : ℝ)) * a) / q - 1) * q) :=
        mul_le_mul hA hB (Real.rpow_nonneg hz q) (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) * (-a) + ((((1 + (k : ℝ)) * a) / q) - 1) * q) :=
        (Real.exp_add _ _).symm
    _ = Real.exp (a - q) := by rw [exponent_sum a q k hq]
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

public theorem PsEExponential : Parisi.PsEExponentialStatement :=
  fun a q k ha ha1 hq => exponential_bound a q k ha ha1 hq

end Parisi.PinSeries.Proofs

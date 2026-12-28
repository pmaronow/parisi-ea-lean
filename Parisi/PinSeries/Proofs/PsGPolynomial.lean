module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

private theorem psg_base_le (A m k : ℕ) (hA : 1 ≤ A) (hm : 4 ≤ m) :
    (k:ℝ) + (A:ℝ) * (m:ℝ)^8 ≤ ((A:ℝ) * (m:ℝ)^8) * (1 + (k:ℝ)) := by
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ m)
  have hA1 : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
  have ha : (1:ℝ) ≤ (A:ℝ) * (m:ℝ)^8 :=
    one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hm1)
  have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hk]

private theorem psg_exp_bound (A m : ℕ) (hA : 1 ≤ A) (hm : 4 ≤ m) :
    ((A:ℝ) * (m:ℝ)^8)^(A*m^3) ≤ Real.exp ((A:ℝ)^2 * (m:ℝ)^19) := by
  have ha0 : (0:ℝ) ≤ (A:ℝ) * (m:ℝ)^8 := by positivity
  have hle : (A:ℝ) * (m:ℝ)^8 ≤ Real.exp ((A:ℝ) * (m:ℝ)^8) := by
    have := Real.add_one_le_exp ((A:ℝ) * (m:ℝ)^8)
    linarith
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ m)
  have hA0 : (0:ℝ) ≤ (A:ℝ)^2 := by positivity
  have hpow : (m:ℝ)^11 ≤ (m:ℝ)^19 := pow_le_pow_right₀ hm1 (by norm_num)
  calc ((A:ℝ) * (m:ℝ)^8)^(A*m^3)
      ≤ (Real.exp ((A:ℝ) * (m:ℝ)^8))^(A*m^3) := pow_le_pow_left₀ ha0 hle _
    _ = Real.exp (((A*m^3 : ℕ) : ℝ) * ((A:ℝ) * (m:ℝ)^8)) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp ((A:ℝ)^2 * (m:ℝ)^19) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hpow hA0]

public theorem PsGPolynomial : Parisi.PsGPolynomialStatement := by
  unfold Parisi.PsGPolynomialStatement
  intro A m k hA hm
  have hbase := psg_base_le A m k hA hm
  have hk0 : (0:ℝ) ≤ (k:ℝ) + (A:ℝ) * (m:ℝ)^8 := by positivity
  have hpow : ((k:ℝ) + (A:ℝ) * (m:ℝ)^8)^(A*m^3)
      ≤ ((A:ℝ) * (m:ℝ)^8 * (1 + (k:ℝ)))^(A*m^3) :=
    pow_le_pow_left₀ hk0 hbase _
  rw [mul_pow] at hpow
  have hk1 : (0:ℝ) ≤ (1 + (k:ℝ))^(A*m^3) := by positivity
  exact le_trans hpow (mul_le_mul_of_nonneg_right (psg_exp_bound A m hA hm) hk1)

end Parisi.PinSeries.Proofs

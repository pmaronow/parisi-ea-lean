module
public import Parisi.MomentBound.Statements.Self

namespace Parisi.MomentBound.Proofs

private theorem xi_le_exp_aux (m : ℕ) (hm : 4 ≤ m) :
    Parisi.Spatial.Xi m 2 1 1 ≤ Real.exp (4 * (m:ℝ)^4) := by
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ (m:ℝ) := by linarith
  have h3 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hXi : Parisi.Spatial.Xi m 2 1 1
      = Real.exp ((m:ℝ)^4) * (3:ℝ)^(m^3) * (2:ℝ)^m := by
    unfold Parisi.Spatial.Xi
    norm_num
  have p1 : (3:ℝ)^(m^3) ≤ Real.exp (((m^3 : ℕ) : ℝ) * 2) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h3 _
  have p2 : (2:ℝ)^m ≤ Real.exp (((m : ℕ) : ℝ) * 1) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h2 _
  have h13 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by linarith)
  have h3m : (m:ℝ)^3 ≤ (m:ℝ)^4 := by
    nlinarith [mul_nonneg (pow_nonneg hm0 3) (by linarith : (0:ℝ) ≤ (m:ℝ) - 1)]
  have hm4 : (m:ℝ) ≤ (m:ℝ)^4 := by
    nlinarith [mul_nonneg hm0 (by linarith : (0:ℝ) ≤ (m:ℝ)^3 - 1)]
  rw [hXi]
  calc Real.exp ((m:ℝ)^4) * (3:ℝ)^(m^3) * (2:ℝ)^m
      ≤ Real.exp ((m:ℝ)^4) * Real.exp (((m^3 : ℕ) : ℝ) * 2)
          * Real.exp (((m : ℕ) : ℝ) * 1) := by gcongr
    _ = Real.exp ((m:ℝ)^4 + ((m^3 : ℕ) : ℝ) * 2 + ((m : ℕ) : ℝ) * 1) := by
          rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (4 * (m:ℝ)^4) := Real.exp_le_exp.mpr (by push_cast; linarith)

public theorem MbXi : Parisi.MbXiStatement := by
  intro C m hC hm
  unfold Parisi.mbA
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ (m:ℝ) := by linarith
  have hX : (0:ℝ) < Parisi.Spatial.Xi m 2 1 1 := by
    unfold Parisi.Spatial.Xi
    positivity
  have hpos : (0:ℝ) ≤ Real.rpow (Parisi.Spatial.Xi m 2 1 1) C :=
    Real.rpow_nonneg hX.le C
  have hR : Real.rpow (Parisi.Spatial.Xi m 2 1 1) C ≤ Real.exp (4 * (m:ℝ)^4 * C) := by
    calc Real.rpow (Parisi.Spatial.Xi m 2 1 1) C
        ≤ Real.rpow (Real.exp (4 * (m:ℝ)^4)) C :=
          Real.rpow_le_rpow hX.le (xi_le_exp_aux m hm) hC.le
      _ = Real.exp (4 * (m:ℝ)^4 * C) := (Real.exp_mul _ _).symm
  have h128 : (128:ℝ)^m ≤ Real.exp ((m:ℝ) * 127) := by
    have h : (128:ℝ) ≤ Real.exp 127 := by linarith [Real.add_one_le_exp 127]
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h _
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h1 : (1:ℝ) ≤ (m:ℝ)^4 := one_le_pow₀ (by linarith)
  have h13 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by linarith)
  have hmm4 : (m:ℝ) ≤ (m:ℝ)^4 := by
    nlinarith [mul_nonneg hm0 (by linarith : (0:ℝ) ≤ (m:ℝ)^3 - 1)]
  have hC4 : 0 ≤ C * (m:ℝ)^4 := mul_nonneg hC.le (by positivity)
  calc 2 * Real.rpow (Parisi.Spatial.Xi m 2 1 1) C * (128:ℝ)^m
      ≤ Real.exp 1 * Real.exp (4 * (m:ℝ)^4 * C) * Real.exp ((m:ℝ) * 127) :=
        mul_le_mul (mul_le_mul h2 hR hpos (by positivity)) h128 (by positivity)
          (by positivity)
    _ = Real.exp (1 + 4 * (m:ℝ)^4 * C + (m:ℝ) * 127) := by
          rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((6 * C + 130) * (m:ℝ)^4) :=
          Real.exp_le_exp.mpr (by nlinarith)

end Parisi.MomentBound.Proofs

module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

private theorem logCost_real (C A m : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hm : 1 ≤ m) :
    (100 * A * m ^ 6) * Real.log (C * (100 * A * m ^ 6)) / m ^ 2 ≤
      10000 * C * A ^ 2 * m ^ 19 := by
  have hq : 0 ≤ 100 * A * m ^ 6 := by positivity
  have hx : 0 ≤ C * (100 * A * m ^ 6) := by positivity
  have hlog : Real.log (C * (100 * A * m ^ 6)) ≤ C * (100 * A * m ^ 6) :=
    Real.log_le_self hx
  have hm2 : 0 < m ^ 2 := by nlinarith
  have hpow : m ^ 12 ≤ m ^ 21 := pow_le_pow_right₀ hm (by norm_num)
  have hc : 0 ≤ 10000 * C * A ^ 2 := by positivity
  have h1 : (100 * A * m ^ 6) * Real.log (C * (100 * A * m ^ 6)) ≤
      (100 * A * m ^ 6) * (C * (100 * A * m ^ 6)) :=
    mul_le_mul_of_nonneg_left hlog hq
  rw [div_le_iff₀ hm2]
  calc (100 * A * m ^ 6) * Real.log (C * (100 * A * m ^ 6))
      ≤ (100 * A * m ^ 6) * (C * (100 * A * m ^ 6)) := h1
    _ = 10000 * C * A ^ 2 * m ^ 12 := by ring
    _ ≤ 10000 * C * A ^ 2 * m ^ 21 := mul_le_mul_of_nonneg_left hpow hc
    _ = 10000 * C * A ^ 2 * m ^ 19 * m ^ 2 := by ring

public theorem PsGLogCost : Parisi.PsGLogCostStatement := by
  intro C A m hC hA hm
  have hC0 : (0:ℝ) ≤ C := by linarith
  have hA0 : (0:ℝ) ≤ (A:ℝ) := Nat.cast_nonneg A
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by
    have h : 1 ≤ m := by omega
    exact_mod_cast h
  exact logCost_real C (A:ℝ) (m:ℝ) hC0 hA0 hm1

end Parisi.PinSeries.Proofs

module
public import Parisi.GrowingComparison.Statements.Scales

namespace Parisi.GrowingComparison.Proofs

private theorem gcSmall_exponent_lower (x t : ℝ) (hx0 : 0 ≤ x) (ht : t ≤ x / 2) :
    -x ^ 2 / 2 ≤ x * (-t) := by
  nlinarith [mul_le_mul_of_nonneg_left ht hx0]

private theorem gcSmall_four_le_exp (x : ℝ) (hx : 32 ≤ x) :
    4 ≤ Real.exp (x ^ 5 / 2 - x ^ 2 / 2) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx2 : (1024 : ℝ) ≤ x ^ 2 := by nlinarith
  have hx3 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
  have hx5 : x ^ 5 = x ^ 2 * x ^ 3 := by ring
  have hmul : x ^ 2 * 1 ≤ x ^ 2 * x ^ 3 := mul_le_mul_of_nonneg_left hx3 (by positivity)
  have hbig : (512 : ℝ) ≤ x ^ 5 / 2 - x ^ 2 / 2 := by
    rw [hx5]
    nlinarith
  have hadd := Real.add_one_le_exp (x ^ 5 / 2 - x ^ 2 / 2)
  linarith

private theorem gcSmall_exp_split (x : ℝ) :
    Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 5 / 2) * Real.exp (x ^ 5 / 2 - x ^ 2 / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

public theorem gcSmallExp : Parisi.gcSmallExpStatement := by
  intro x t hx ht
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h1 : -x ^ 2 / 2 ≤ x * (-t) := gcSmall_exponent_lower x t hx0 ht
  have hE : Real.exp (-x ^ 2 / 2) ≤ Real.exp (x * (-t)) := Real.exp_le_exp.mpr h1
  refine ⟨hE, ?_⟩
  have h4 : 4 ≤ Real.exp (x ^ 5 / 2 - x ^ 2 / 2) := gcSmall_four_le_exp x hx
  have hpos : 0 < Real.exp (-x ^ 5 / 2) := Real.exp_pos _
  have h2 : 4 * Real.exp (-x ^ 5 / 2) ≤ Real.exp (-x ^ 2 / 2) := by
    rw [gcSmall_exp_split x]
    nlinarith
  linarith

end Parisi.GrowingComparison.Proofs

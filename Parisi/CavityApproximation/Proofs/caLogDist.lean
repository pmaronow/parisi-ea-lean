module
public import Parisi.CavityApproximation.Statements.Rate

namespace Parisi.CavityApproximation.Proofs

private theorem log_sub_le_div_of_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have e : (x - y) / y = x / y - 1 := by
    rw [sub_div, div_self hy.ne']
  linarith

private theorem log_sub_le_abs_mul_of_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ |x - y| * (x⁻¹ + y⁻¹) := by
  have h1 := log_sub_le_div_of_pos x y hx hy
  rw [div_eq_mul_inv] at h1
  have pxi : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  have pyi : 0 ≤ y⁻¹ := inv_nonneg.mpr hy.le
  have s1 : (x - y) * y⁻¹ ≤ |x - y| * y⁻¹ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) pyi
  have s2 : |x - y| * y⁻¹ ≤ |x - y| * (x⁻¹ + y⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

public theorem caLogDist : Parisi.caLogDistStatement := by
  unfold Parisi.caLogDistStatement
  intro x y hx hy
  have hup := log_sub_le_abs_mul_of_pos x y hx hy
  have hdn := log_sub_le_abs_mul_of_pos y x hy hx
  have e1 : |y - x| = |x - y| := abs_sub_comm y x
  have e2 : y⁻¹ + x⁻¹ = x⁻¹ + y⁻¹ := add_comm _ _
  rw [e1, e2] at hdn
  rw [abs_le]
  constructor
  · linarith
  · exact hup

end Parisi.CavityApproximation.Proofs

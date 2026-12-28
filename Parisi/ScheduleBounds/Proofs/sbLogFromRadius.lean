module
public import Parisi.ScheduleBounds.Statements.Support

namespace Parisi.ScheduleBounds.Proofs

private theorem two_add_le_exp_two_add (R : ℕ) (u : ℝ) (hR : 2 ≤ R)
    (h : (R : ℝ) ≤ 2 * Real.exp u) (h4 : 4 ≤ Real.exp 2) :
    2 + (R : ℝ) ≤ Real.exp (2 + u) := by
  have hR' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h1 : 2 + (R : ℝ) ≤ 2 * (R : ℝ) := by linarith
  have h2 : 2 * (R : ℝ) ≤ 4 * Real.exp u := by linarith
  have hu : 0 ≤ Real.exp u := Real.exp_nonneg u
  have h3 : 4 * Real.exp u ≤ Real.exp 2 * Real.exp u :=
    mul_le_mul_of_nonneg_right h4 hu
  have hexp : Real.exp (2 + u) = Real.exp 2 * Real.exp u := Real.exp_add 2 u
  rw [hexp]
  linarith

public theorem sbLogFromRadius : Parisi.sbLogFromRadiusStatement := by
  unfold Parisi.sbLogFromRadiusStatement
  intro h4 R u hR h
  have hpos : (0 : ℝ) < 2 + (R : ℝ) := by positivity
  rw [Real.log_le_iff_le_exp hpos]
  exact two_add_le_exp_two_add R u hR h h4

end Parisi.ScheduleBounds.Proofs

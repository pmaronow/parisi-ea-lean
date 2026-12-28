module
public import Parisi.ScheduleBounds.Statements.Iteration

namespace Parisi.ScheduleBounds.Proofs

private theorem sb_div_mul_le_half (D : ℝ) (p m : ℕ) (hD : 0 < D) (hm : m = 2*p+2) :
    D / (m : ℝ) * (p : ℝ) ≤ D / 2 := by
  have hmR : (m : ℝ) = 2 * (p : ℝ) + 2 := by
    subst hm
    push_cast
    ring
  have hpos : (0 : ℝ) < (m : ℝ) := by
    rw [hmR]
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos, hmR]
  nlinarith

public theorem sbTerminalExponent : Parisi.sbTerminalExponentStatement := by
  intro D p m hD hm
  have h := sb_div_mul_le_half D p m hD hm
  have hexp : (-1 + D / (m : ℝ)) * (p : ℝ) = -(p : ℝ) + D / (m : ℝ) * (p : ℝ) := by
    ring
  rw [hexp]
  linarith

end Parisi.ScheduleBounds.Proofs

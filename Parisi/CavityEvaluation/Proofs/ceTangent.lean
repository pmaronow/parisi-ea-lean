module
public import Parisi.CavityEvaluation.Statements.Fiber

namespace Parisi.CavityEvaluation.Proofs

private theorem ceTangent_first (a u : ℝ) : a ^ 2 + (2 * a) * (u - a) ≤ u ^ 2 := by
  have key : u ^ 2 - (a ^ 2 + (2 * a) * (u - a)) = (u - a) ^ 2 := by ring
  have hsq : 0 ≤ (u - a) ^ 2 := sq_nonneg (u - a)
  linarith

private theorem ceTangent_second (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    a⁻¹ ^ 2 + (-2 * a⁻¹ ^ 3) * (u - a) ≤ u⁻¹ ^ 2 := by
  have ha' : a ≠ 0 := ha.ne'
  have hu' : u ≠ 0 := hu.ne'
  have key : u⁻¹ ^ 2 - (a⁻¹ ^ 2 + (-2 * a⁻¹ ^ 3) * (u - a))
      = (u - a) ^ 2 * (2 * u + a) / (a ^ 3 * u ^ 2) := by
    field_simp
    ring
  have hnum : 0 ≤ (u - a) ^ 2 * (2 * u + a) :=
    mul_nonneg (sq_nonneg (u - a)) (by linarith)
  have hden : 0 < a ^ 3 * u ^ 2 := mul_pos (pow_pos ha 3) (pow_pos hu 2)
  have hnonneg : 0 ≤ (u - a) ^ 2 * (2 * u + a) / (a ^ 3 * u ^ 2) :=
    div_nonneg hnum hden.le
  linarith

public theorem ceTangent : Parisi.ceTangentStatement := by
  unfold Parisi.ceTangentStatement
  intro a u ha hu
  exact ⟨ceTangent_first a u, ceTangent_second a u ha hu⟩

end Parisi.CavityEvaluation.Proofs

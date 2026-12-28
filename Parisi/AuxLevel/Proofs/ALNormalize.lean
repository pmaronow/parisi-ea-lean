module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

private theorem alNormalize_energy (r N h B E : ℝ)
    (hB : B ≤ N + 2 * r * (N * h)) (hE : E ≤ 2 * B + N + r * (N * h)) :
    E ≤ 3 * N + 5 * r * (N * h) := by
  linarith

private theorem alNormalize_common (r N h : ℝ) (hr : 0 < r) (hN : 0 < N) :
    (3 / r + 5 * h) * (r * N) = 3 * N + 5 * r * (N * h) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hN0 : N ≠ 0 := hN.ne'
  field_simp

public theorem ALNormalize : Parisi.ALNormalizeStatement := by
  unfold Parisi.ALNormalizeStatement
  intro r N h B E hr hN hB hE
  have hE' : E ≤ 3 * N + 5 * r * (N * h) := alNormalize_energy r N h B E hB hE
  have hrN : 0 < r * N := mul_pos hr hN
  rw [div_div, div_le_iff₀ hrN, alNormalize_common r N h hr hN]
  exact hE'

end Parisi.AuxLevel.Proofs

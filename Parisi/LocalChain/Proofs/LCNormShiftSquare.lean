module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

private lemma lcns_sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma lcns_sizeSq_add_le {d : Parisi.Dim} {L : Parisi.Side}
    (u v : Parisi.Spatial.Vec d L) (c : ℝ) :
    Parisi.Spatial.sizeSq (fun x => u x + c * v x) ≤
      2 * Parisi.Spatial.sizeSq u + 2 * (c ^ 2 * Parisi.Spatial.sizeSq v) := by
  unfold Parisi.Spatial.sizeSq
  calc ∑ x, (u x + c * v x) ^ 2
      ≤ ∑ x, (2 * u x ^ 2 + 2 * (c ^ 2 * v x ^ 2)) := by
        apply Finset.sum_le_sum
        intro x _
        have h := lcns_sq_add_le (u x) (c * v x)
        rw [mul_pow] at h
        linarith
    _ = 2 * ∑ x, u x ^ 2 + 2 * (c ^ 2 * ∑ x, v x ^ 2) := by
        rw [Finset.sum_add_distrib]
        simp only [← Finset.mul_sum]

public theorem LCNormShiftSquare : Parisi.LCNormShiftSquareStatement := by
  unfold Parisi.LCNormShiftSquareStatement
  intro d L u v c B hu hv
  have h := lcns_sizeSq_add_le u v c
  linarith

end Parisi.LocalChain.Proofs

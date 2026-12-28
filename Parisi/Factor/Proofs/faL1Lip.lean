module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

private theorem faL1Lip_aux (M x y n : ℝ) (hM : 0 ≤ M) (hn : 0 ≤ n)
    (h : n ^ 2 ≤ M ^ 2 * (x ^ 2 + y ^ 2)) : n ≤ M * (|x| + |y|) := by
  rw [← sq_le_sq₀ hn (mul_nonneg hM (add_nonneg (abs_nonneg x) (abs_nonneg y)))]
  have hxy : 0 ≤ |x| * |y| := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have hsq : x ^ 2 + y ^ 2 ≤ (|x| + |y|) ^ 2 := by
    nlinarith [sq_abs x, sq_abs y, hxy]
  calc n ^ 2 ≤ M ^ 2 * (x ^ 2 + y ^ 2) := h
    _ ≤ M ^ 2 * (|x| + |y|) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg M)
    _ = (M * (|x| + |y|)) ^ 2 := by ring

public theorem faL1Lip : Parisi.faL1LipStatement := by
  intro M φ hM hφ a b c d
  exact faL1Lip_aux M (a - c) (b - d) _ hM (norm_nonneg _) (hφ a b c d)

end Parisi.Factor.Proofs

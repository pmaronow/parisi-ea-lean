module
public import Parisi.Permutations.Statements.Upper

namespace Parisi.Permutations.Proofs

private theorem perm_correction_inner (n r : ℝ) (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) :
    (n - 1) * (r / (n - 1) - 1 / n) = r - (1 - 1 / n) := by
  have h1 : (n - 1) * (r / (n - 1)) = r := by
    field_simp
  have h2 : (n - 1) * (1 / n) = 1 - 1 / n := by
    rw [mul_one_div, sub_div, div_self hn0]
  rw [mul_sub, h1, h2]

public theorem PermCorrection : Parisi.PermCorrectionStatement := by
  intro n r hn
  have hpos : 0 < n - 1 := sub_pos.mpr hn
  have hnpos : 0 < n := by linarith
  have key := perm_correction_inner n r hnpos.ne' hpos.ne'
  rw [mul_max_of_nonneg _ _ hpos.le, mul_zero, key]

end Parisi.Permutations.Proofs

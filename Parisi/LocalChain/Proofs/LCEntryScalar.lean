module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

private theorem lcEntry_quarter (P h D : ℝ) (hP : 0 ≤ P) (hh : h ≤ 1 / (4 * D)) :
    P * h ≤ P / (4 * D) := by
  have h1 : P * h ≤ P * (1 / (4 * D)) := mul_le_mul_of_nonneg_left hh hP
  rwa [mul_one_div] at h1

private theorem lcEntry_half (P D : ℝ) (hP : 0 ≤ P) (hD : 0 < D) :
    P / (4 * D) + P / (4 * D) ≤ P / D := by
  rw [← add_div, div_le_div_iff₀ (by positivity) hD]
  nlinarith [mul_nonneg hP hD.le]

public theorem LCEntryScalar : Parisi.LCEntryScalarStatement := by
  intro D j hD
  have hP : (0:ℝ) ≤ 2 ^ j := by positivity
  have hq : (2:ℝ) ^ j / (4 * D) ≤ 2 ^ j / D := by
    apply div_le_div_of_nonneg_left hP hD
    linarith
  refine ⟨hq, ?_⟩
  intro h A B hh hAB hB
  have h1 : |A - B| ≤ 2 ^ j / (4 * D) := le_trans hAB (lcEntry_quarter _ _ _ hP hh)
  have h2 : |A| ≤ |A - B| + |B| := by
    have h3 := abs_add_le (A - B) B
    rwa [sub_add_cancel] at h3
  have h4 : |A| ≤ 2 ^ j / (4 * D) + 2 ^ j / (4 * D) :=
    le_trans h2 (add_le_add h1 hB)
  exact le_trans h4 (lcEntry_half _ _ hP hD)

end Parisi.LocalChain.Proofs

public theorem Parisi.LCEntryScalar : Parisi.LCEntryScalarStatement :=
  Parisi.LocalChain.Proofs.LCEntryScalar

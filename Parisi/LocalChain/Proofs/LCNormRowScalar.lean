module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

private theorem rowScalar_sq_le (c q : ℝ) (hc0 : 0 ≤ c) (hcq : c ≤ q) (hq1 : q ≤ 1) :
    c ^ 2 ≤ q := by
  have hc1 : c ≤ 1 := le_trans hcq hq1
  nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]

private theorem rowScalar_four_mul (D : ℝ) (hD : 0 < D) :
    4 * (1 / (2 * D)) = (Real.sqrt (2 / D)) ^ 2 := by
  have h2 : (0 : ℝ) ≤ 2 / D := div_nonneg (by norm_num) hD.le
  have hne1 : (2 : ℝ) * D ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hD)
  have hne2 : D ≠ 0 := ne_of_gt hD
  rw [Real.sq_sqrt h2, mul_one_div, div_eq_div_iff hne1 hne2]
  ring

public theorem LCNormRowScalar : Parisi.LCNormRowScalarStatement := by
  unfold Parisi.LCNormRowScalarStatement
  intro d c
  dsimp only
  intro hq0 hq1 hc0 hcq
  have hD : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr d.pos
  refine ⟨rowScalar_sq_le c _ hc0 hcq hq1, ?_⟩
  exact rowScalar_four_mul (d.val : ℝ) hD

end Parisi.LocalChain.Proofs

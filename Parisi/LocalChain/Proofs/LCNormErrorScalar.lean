module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

theorem lcNormErrorScalar_one_le_two_pow (j : ℕ) : (1:ℝ) ≤ (2:ℝ)^j :=
  one_le_pow₀ (by norm_num)

theorem lcNormErrorScalar_nonneg (j : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    0 ≤ ((2:ℝ)^j - 1) * h :=
  mul_nonneg (sub_nonneg.mpr (lcNormErrorScalar_one_le_two_pow j)) hh

theorem lcNormErrorScalar_rec (j : ℕ) (h : ℝ) :
    h + 2 * (((2:ℝ)^j - 1) * h) = ((2:ℝ)^(j+1) - 1) * h := by
  rw [pow_succ]
  ring

theorem lcNormErrorScalar_le (j : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    ((2:ℝ)^j - 1) * h ≤ 2^j * h :=
  mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hh

public theorem LCNormErrorScalar : Parisi.LCNormErrorScalarStatement := by
  unfold Parisi.LCNormErrorScalarStatement
  intro j h hh
  exact ⟨lcNormErrorScalar_nonneg j h hh, lcNormErrorScalar_rec j h,
    lcNormErrorScalar_le j h hh⟩

end Parisi.LocalChain.Proofs

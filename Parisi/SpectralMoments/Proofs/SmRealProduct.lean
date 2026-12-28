module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

private theorem sm_prod_bound {ι : Type*} [DecidableEq ι] (c : ι → ℝ)
    (hc : ∀ j, |c j| ≤ 1) (s : Finset ι) :
    |∏ j ∈ s, c j| ≤ 1 ∧ 1 - ∏ j ∈ s, c j ≤ ∑ j ∈ s, (1 - c j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hP, hS⟩ := ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hca : |c a| ≤ 1 := hc a
    obtain ⟨hca_lo, hca_hi⟩ := abs_le.mp hca
    have hPle : ∏ j ∈ s, c j ≤ 1 := le_trans (le_abs_self _) hP
    have h1c : 0 ≤ 1 - c a := by linarith
    have hmul : (∏ j ∈ s, c j) * (1 - c a) ≤ 1 * (1 - c a) :=
      mul_le_mul_of_nonneg_right hPle h1c
    constructor
    · rw [abs_mul]
      calc |c a| * |∏ j ∈ s, c j| ≤ 1 * 1 :=
            mul_le_mul hca hP (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    · nlinarith [hmul, hS]

public theorem SmRealProduct : Parisi.SmRealProductStatement := by
  intro d c hc
  exact (sm_prod_bound c hc Finset.univ).2

end Parisi.SpectralMoments.Proofs

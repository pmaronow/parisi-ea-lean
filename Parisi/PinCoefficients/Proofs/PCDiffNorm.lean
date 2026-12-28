module
public import Parisi.PinCoefficients.Statements.Selector

namespace Parisi.PinCoefficients.Proofs

open Parisi.PC

private theorem abs_diff_le_mass_mul (ι : Type) [Fintype ι] (α : ι → ℕ) (f : (ι → ℝ) → ℝ) (E : ℝ)
    (hf : ∀ ν ∈ grid α, |f (point ν)| ≤ E) :
    |diff α f| ≤ (∑ ν ∈ grid α, |∏ x, weight (α x) (ν x)|) * E := by
  unfold diff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ν hν => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf ν hν) (abs_nonneg _)

public theorem PCDiffNorm : Parisi.PCDiffNormStatement := by
  intro hmass ι _ α f E hf
  have h := abs_diff_le_mass_mul ι α f E hf
  rw [hmass ι α] at h
  exact h

end Parisi.PinCoefficients.Proofs

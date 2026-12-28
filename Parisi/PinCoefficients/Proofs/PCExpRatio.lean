module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

private theorem pcExpRatio_den_pos {d : Dim} {L : Side} (h : Spin (Torus d L) → ℝ) :
    0 < ∑ σ : Spin (Torus d L), Real.exp (h σ) := by
  have hne : (Finset.univ : Finset (Spin (Torus d L))).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) hne

private theorem pcExpRatio_num_le {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    (h : Spin (Torus d L) → ℝ) (hF : ∀ σ, |F σ| ≤ 1) :
    |∑ σ, F σ * Real.exp (h σ)| ≤ ∑ σ, Real.exp (h σ) := by
  calc |∑ σ, F σ * Real.exp (h σ)|
      ≤ ∑ σ, |F σ * Real.exp (h σ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, Real.exp (h σ) := by
      refine Finset.sum_le_sum (fun σ _ => ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hF σ)

private theorem pcExpRatio_bound {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    (h : Spin (Torus d L) → ℝ) (hF : ∀ σ, |F σ| ≤ 1) :
    |(∑ σ, F σ * Real.exp (h σ)) / ∑ σ, Real.exp (h σ)| ≤ 1 := by
  have hD := pcExpRatio_den_pos h
  have hN := pcExpRatio_num_le F h hF
  rw [abs_div, abs_of_pos hD, div_le_one hD]
  exact hN

public theorem PCExpRatio : Parisi.PCExpRatioStatement := by
  intro p d L B i e e' s z _hz H hsum F hF
  have hval : Parisi.PC.value p i B F e' =
      (∑ σ, F σ * Real.exp (H σ)) / ∑ σ, Real.exp (H σ) := rfl
  have h1 := hsum (fun _ => 1)
  simp only [one_mul] at h1
  have hEF := hsum F
  have hZne : ∑ σ, Real.exp (H σ) ≠ 0 := (pcExpRatio_den_pos H).ne'
  rw [hval]
  refine ⟨pcExpRatio_bound F H hF, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hZne, hEF, h1]
  ring

end Parisi.PinCoefficients.Proofs

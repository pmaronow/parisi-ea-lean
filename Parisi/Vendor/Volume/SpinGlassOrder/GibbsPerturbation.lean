-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.FiniteLogPartitionHessian
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace SpinGlass

open scoped BigOperators Classical

noncomputable section

variable {Ω : Type} [Fintype Ω]

def finiteEnergyMean (E f : Ω → ℝ) : ℝ :=
  (∑ σ, Real.exp (E σ) * f σ) / ∑ σ, Real.exp (E σ)

variable [Nonempty Ω]

private theorem abs_finiteLinearMean_le {n : ℕ} (A : Fin n → Ω → ℝ) (x : Fin n → ℝ)
    (f : Ω → ℝ) {C : ℝ} (h : ∀ σ, |f σ| ≤ C) : |finiteLinearMean A x f| ≤ C := by
  have hZ := finiteLinearPartition_pos A x
  rw [finiteLinearMean, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  unfold finiteLinearPartition finiteLinearWeightedSum
  simp only [mul_one, Finset.mul_sum]
  calc
    _ ≤ ∑ σ, |Real.exp (finiteLinearScore A x σ) * f σ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (h σ) (Real.exp_nonneg _)

theorem abs_finiteEnergyMean_perturbation_le (E δ f : Ω → ℝ) {C D : ℝ}
    (hf : ∀ σ, |f σ| ≤ C) (hδ : ∀ σ, |δ σ| ≤ D) :
    |finiteEnergyMean (fun σ => E σ + δ σ) f - finiteEnergyMean E f| ≤ 2 * C * D := by
  obtain ⟨σ₀⟩ := ‹Nonempty Ω›
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf σ₀)
  let A : Fin 2 → Ω → ℝ := ![E, δ]
  let x : Fin 2 → ℝ := ![1, 0]
  let curve (u : ℝ) := finiteLinearMean A (Function.update x 1 u) f
  let slope (u : ℝ) :=
    finiteLinearMean A (Function.update x 1 u) (fun σ => δ σ * f σ) -
      finiteLinearMean A (Function.update x 1 u) f *
        finiteLinearMean A (Function.update x 1 u) δ
  have hDeriv (u : ℝ) : HasDerivAt curve (slope u) u :=
    hasDerivAt_finiteLinearMean_coordinate A x 1 f u
  have hBound (u : ℝ) : ‖slope u‖ ≤ 2 * C * D := by
    let y := Function.update x 1 u
    have hprod (σ : Ω) : |δ σ * f σ| ≤ D * C := by
      rw [abs_mul]
      exact mul_le_mul (hδ σ) (hf σ) (abs_nonneg _) ((abs_nonneg _).trans (hδ σ))
    rw [Real.norm_eq_abs]
    calc
      |slope u| ≤ |finiteLinearMean A y (fun σ => δ σ * f σ)| +
          |finiteLinearMean A y f * finiteLinearMean A y δ| := abs_sub _ _
      _ ≤ D * C + C * D := by
        rw [abs_mul]
        exact add_le_add (abs_finiteLinearMean_le A y _ hprod)
          (mul_le_mul (abs_finiteLinearMean_le A y _ hf)
            (abs_finiteLinearMean_le A y _ hδ) (abs_nonneg _) hC)
      _ = 2 * C * D := by ring
  have hDifference : ‖curve 1 - curve 0‖ ≤ 2 * C * D :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun u _ => (hDeriv u).hasDerivWithinAt) (fun u _ => hBound u)
  have hScore (u : ℝ) (σ : Ω) :
      finiteLinearScore A (Function.update x 1 u) σ = E σ + u * δ σ := by
    simp [finiteLinearScore, Fin.sum_univ_two, A, x]
  have hCurve (u : ℝ) : curve u = finiteEnergyMean (fun σ => E σ + u * δ σ) f := by
    simp only [curve, finiteLinearMean, finiteLinearPartition, finiteLinearWeightedSum,
      finiteEnergyMean, hScore, mul_one]
  simpa only [Real.norm_eq_abs, hCurve, one_mul, zero_mul, add_zero] using hDifference

end

end SpinGlass

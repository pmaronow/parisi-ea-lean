module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma abs_sign_one (s : Bool) : |Parisi.sign s| = 1 := by
  unfold Parisi.sign
  split_ifs <;> norm_num

private lemma abs_projectedTrace_le (d : Dim) (L : Side) (σ : Spin (Torus d L))
    (M : Mat d L) (B : ℝ) (hB : ∀ x y, |M x y| ≤ B) :
    |projectedTrace σ M| ≤ ∑ x, ∑ y, |centered d L x y| * B := by
  unfold projectedTrace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [abs_mul, abs_sign_one, mul_one]
  exact mul_le_mul_of_nonneg_left (hB y x) (abs_nonneg _)

private lemma measurable_projectedTrace (p : Parameters) (d : Dim) (L : Side)
    (k : ℕ) (σ : Spin (Torus d L))
    (hH : ∀ i j, Measurable (fun z : Inputs d L → ℝ => levelHessian p z k i j)) :
    Measurable (fun z : Inputs d L → ℝ => projectedTrace σ (levelHessian p z k)) := by
  unfold projectedTrace
  refine Finset.measurable_sum _ fun x _ => ?_
  refine Finset.measurable_sum _ fun y _ => ?_
  exact ((hH y x).const_mul (centered d L x y * Parisi.sign (σ y))).mul_const
    (Parisi.sign (σ x))

private lemma projectedTrace_hess_bound (p : Parameters) (d : Dim) (L : Side)
    (k : ℕ) (σ : Spin (Torus d L))
    (hBd : ∀ z : Inputs d L → ℝ, ∀ i j, |levelHessian p z k i j| ≤ 2 * (levels d : ℝ))
    (z : Inputs d L → ℝ) :
    |projectedTrace σ (levelHessian p z k)| ≤
      ∑ x, ∑ y, |centered d L x y| * (2 * (levels d : ℝ)) :=
  abs_projectedTrace_le d L σ (levelHessian p z k) (2 * (levels d : ℝ)) (hBd z)

public theorem ALHessSmall : Parisi.ALHessSmallStatement := by
  unfold Parisi.ALHessSmallStatement
  intro p d L hR k hk σ
  unfold Parisi.alRegular at hR
  obtain ⟨_, _, hHM, _, hBd⟩ := hR
  have hHk : ∀ i j, Measurable (fun z : Inputs d L → ℝ => levelHessian p z k i j) :=
    hHM k hk
  have hBk : ∀ z : Inputs d L → ℝ, ∀ i j,
      |levelHessian p z k i j| ≤ 2 * (levels d : ℝ) :=
    fun z i j => hBd k hk z i j
  unfold Parisi.alSmall Parisi.alHess
  refine ⟨measurable_projectedTrace p d L k σ hHk, ?_⟩

  set K : ℝ := ∑ x, ∑ y, |centered d L x y| * (2 * (levels d : ℝ)) with hKdef
  have hK : 0 ≤ K := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    positivity
  refine ⟨K + 1, by linarith, fun z => ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by
    nlinarith [norm_nonneg z]
  have h2 : (K + 1) * 1 ≤ (K + 1) * (1 + ‖z‖) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : |projectedTrace σ (levelHessian p z k)| ≤ K :=
    projectedTrace_hess_bound p d L k σ hBk z
  show |projectedTrace σ (levelHessian p z k)| ≤ (K + 1) * (1 + ‖z‖) ^ 2
  rw [mul_one] at h2
  linarith

end Parisi.AuxLevel.Proofs

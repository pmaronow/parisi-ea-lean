module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath

private theorem weighted_variance_nonneg {ι : Type*} [Fintype ι] (w B : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    0 ≤ ∑ i, w i * B i ^ 2 - (∑ i, w i * B i) ^ 2 := by
  have key : ∑ i, w i * (B i - ∑ j, w j * B j) ^ 2
      = ∑ i, w i * B i ^ 2 - (∑ j, w j * B j) ^ 2 := by
    have e1 : ∀ i, w i * (B i - ∑ j, w j * B j) ^ 2
        = (w i * B i ^ 2 - 2 * (∑ j, w j * B j) * (w i * B i))
          + (∑ j, w j * B j) ^ 2 * w i := fun i => by ring
    simp only [e1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hw1]
    ring
  have hnn : 0 ≤ ∑ i, w i * (B i - ∑ j, w j * B j) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
  rw [key] at hnn
  exact hnn

public theorem auxPathSpinVariance : Parisi.auxPathSpinVarianceStatement := by
  intro d L H j x hH B
  unfold firstLaw at hH
  obtain ⟨w, hw0, hw1, hw⟩ := hH
  have h1 : dOne H (sqTest B) j x = ∑ σ, w σ * B σ ^ 2 :=
    (hw (sqTest B)).trans rfl
  have h2 : dOne H B j x = ∑ σ, w σ * B σ := hw B
  unfold varianceAt
  rw [h1, h2]
  exact weighted_variance_nonneg w B hw0 hw1

end Parisi.AuxPath.Proofs

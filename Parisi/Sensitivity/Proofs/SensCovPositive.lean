module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open Parisi Parisi.Local

private theorem quadForm_nonneg {ι : Type} [Fintype ι] (w F G : ι → ℝ) (x : ℝ)
    (hnn : ∀ σ, 0 ≤ w σ) (hw : ∑ σ, w σ = 1) :
    0 ≤ ((∑ σ, w σ * (F σ * F σ)) - (∑ σ, w σ * F σ) * (∑ σ, w σ * F σ)) * (x * x)
      + (2 * ((∑ σ, w σ * (F σ * G σ)) - (∑ σ, w σ * F σ) * (∑ σ, w σ * G σ))) * x
      + ((∑ σ, w σ * (G σ * G σ)) - (∑ σ, w σ * G σ) * (∑ σ, w σ * G σ)) := by
  have hpt : ∀ σ, w σ * (x * F σ + G σ - (x * (∑ τ, w τ * F τ) + ∑ τ, w τ * G τ)) ^ 2
      = x * x * (w σ * (F σ * F σ)) + (2 * x) * (w σ * (F σ * G σ)) + w σ * (G σ * G σ)
        + (-(2 * (x * (∑ τ, w τ * F τ) + ∑ τ, w τ * G τ) * x)) * (w σ * F σ)
        + (-(2 * (x * (∑ τ, w τ * F τ) + ∑ τ, w τ * G τ))) * (w σ * G σ)
        + ((x * (∑ τ, w τ * F τ) + ∑ τ, w τ * G τ) * (x * (∑ τ, w τ * F τ) + ∑ τ, w τ * G τ))
          * w σ := by
    intro σ
    ring
  have hsq : 0 ≤ ∑ σ, w σ * (x * F σ + G σ - (x * (∑ τ, w τ * F τ) + ∑ τ, w τ * G τ)) ^ 2 :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (hnn σ) (sq_nonneg _)
  rw [Finset.sum_congr rfl (fun σ _ => hpt σ)] at hsq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsq
  rw [hw] at hsq
  exact hsq.trans_eq (by ring)

public theorem SensCovPositive : Parisi.SensCovPositiveStatement := by
  unfold Parisi.SensCovPositiveStatement
  intro hW V _ _ a z f g x
  obtain ⟨hnn, hsum, -⟩ := (hW V a).2 z
  exact quadForm_nonneg (fun σ => spinWeight a z σ) (fun σ => f (gaugeNoise σ z))
    (fun σ => g (gaugeNoise σ z)) x hnn hsum

end Parisi.Sensitivity.Proofs

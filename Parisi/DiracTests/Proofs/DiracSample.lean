module
public import Parisi.DiracTests.Statements.Limits

namespace Parisi.DiracTests.Proofs

open Parisi MeasureTheory Filter

private lemma norm_replica_integral_le {V : Type} (G : Law (Spin V))
    (F : (ℕ → Spin V) → ℝ) (C : ℝ) (hF : ∀ σ, ‖F σ‖ ≤ C) :
    ‖∫ σ, F σ ∂(replicas G).toMeasure‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (replicas G).toMeasure)
    (Filter.Eventually.of_forall hF)
  rwa [probReal_univ, mul_one] at h

public theorem DiracSample : Parisi.DiracSampleStatement := by
  intro V _ P A f hb hwin hjoint
  have hF : Continuous (fun σ : ℕ → Spin V => f (window A σ)) := f.continuous.comp hwin
  have hbound : ∀ σ : ℕ → Spin V, ‖f (window A σ)‖ ≤ ‖f‖ :=
    fun σ => ContinuousMap.norm_coe_le_norm f _
  have hmeasF : Measurable (fun σ : ℕ → Spin V => f (window A σ)) := hF.measurable
  have hmeasH : Measurable (fun G : Law (Spin V) =>
      ∫ σ, f (window A σ) ∂(replicas G).toMeasure) := hjoint.measurable
  dsimp only [DiracIntegrals]
  refine ⟨hmeasF, fun G => ?_, hmeasH, ?_⟩
  · exact Integrable.of_bound hmeasF.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall hbound)
  · exact Integrable.of_bound hmeasH.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun G => norm_replica_integral_le G _ _ hbound)

end Parisi.DiracTests.Proofs

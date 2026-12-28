module
public import Parisi.Coherence.Statements.Law

open MeasureTheory ProbabilityTheory

namespace Parisi.Coherence.Proofs

private theorem bounded_integrable {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (F : α → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ x, ‖F x‖ ≤ C) : Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private theorem replica_integral_norm_le {X : Type} [MeasurableSpace X]
    (F : (ℕ → X) → ℝ) (C : ℝ) (hC : ∀ σ, ‖F σ‖ ≤ C) (P : Parisi.Law X) :
    ‖∫ σ, F σ ∂(Parisi.replicas P).toMeasure‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (Parisi.replicas P).toMeasure)
    (Filter.Eventually.of_forall hC)
  rw [probReal_univ, mul_one] at h
  exact h

private theorem replica_integral_measurable {X : Type} [MeasurableSpace X]
    (hrep : Measurable (Parisi.replicas (X := X))) (F : (ℕ → X) → ℝ) (hF : Measurable F) :
    Measurable (fun P : Parisi.Law X => ∫ σ, F σ ∂(Parisi.replicas P).toMeasure) := by
  let K : Kernel (Parisi.Law X) (ℕ → X) :=
    ⟨fun P => (Parisi.replicas P).toMeasure, measurable_subtype_coe.comp hrep⟩
  have hK : StronglyMeasurable fun P : Parisi.Law X => ∫ σ, F σ ∂K P :=
    hF.stronglyMeasurable.integral_kernel
  exact hK.measurable

end Parisi.Coherence.Proofs

public theorem Parisi.CoherenceKernelIntegral : Parisi.CoherenceKernelIntegralStatement := by
  intro d L hrep F C hF hC
  refine ⟨fun G => Parisi.Coherence.Proofs.bounded_integrable _ F hF C (fun σ => hC σ), ?_⟩
  intro Ω _ μ _ G hG
  have hm : Measurable (fun ω => ∫ σ, F σ ∂(Parisi.replicas (G ω)).toMeasure) :=
    (Parisi.Coherence.Proofs.replica_integral_measurable hrep F hF).comp hG
  exact ⟨hm, Parisi.Coherence.Proofs.bounded_integrable μ
    (fun ω => ∫ σ, F σ ∂(Parisi.replicas (G ω)).toMeasure) hm C
    (fun ω => Parisi.Coherence.Proofs.replica_integral_norm_le F C hC (G ω))⟩

namespace Parisi.Coherence.Proofs

public theorem CoherenceKernelIntegral : Parisi.CoherenceKernelIntegralStatement :=
  _root_.Parisi.CoherenceKernelIntegral

end Parisi.Coherence.Proofs

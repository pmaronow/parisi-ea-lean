module
public import Parisi.GlobalJensen.Statements.Integration
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory

namespace Parisi.GlobalJensen.Proofs

private theorem replica_integral_norm_le {X : Type} [MeasurableSpace X]
    (F : (ℕ → X) → ℝ) (C : ℝ) (hC : ∀ σ, ‖F σ‖ ≤ C) (G : Parisi.Law X) :
    ‖∫ σ, F σ ∂(Parisi.replicas G).toMeasure‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (Parisi.replicas G).toMeasure)
    (Filter.Eventually.of_forall hC)
  rw [probReal_univ, mul_one] at h
  exact h

private theorem replica_integral_measurable {X : Type} [MeasurableSpace X]
    (hrep : Measurable (Parisi.replicas (X := X))) (F : (ℕ → X) → ℝ) (hF : Measurable F) :
    Measurable (fun G : Parisi.Law X => ∫ σ, F σ ∂(Parisi.replicas G).toMeasure) := by
  let K : Kernel (Parisi.Law X) (ℕ → X) :=
    ⟨fun G => (Parisi.replicas G).toMeasure, measurable_subtype_coe.comp hrep⟩
  have hK : StronglyMeasurable fun G : Parisi.Law X => ∫ σ, F σ ∂K G :=
    hF.stronglyMeasurable.integral_kernel
  exact hK.measurable

public theorem globalJensenReplicaBounded : Parisi.globalJensenReplicaBoundedStatement := by
  intro X _ hrep P F C _hC hF hFb
  have hmeas := replica_integral_measurable hrep F hF
  refine ⟨fun G => Integrable.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall hFb), hmeas, ?_⟩
  exact Integrable.of_bound hmeas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun G => replica_integral_norm_le F C hFb G)

end Parisi.GlobalJensen.Proofs

public theorem Parisi.globalJensenReplicaBounded : Parisi.globalJensenReplicaBoundedStatement :=
  Parisi.GlobalJensen.Proofs.globalJensenReplicaBounded

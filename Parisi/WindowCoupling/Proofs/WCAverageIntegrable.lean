module
public import Parisi.WindowCoupling.Statements.Labels

open MeasureTheory ProbabilityTheory

namespace Parisi.WindowCoupling.Proofs

private noncomputable def wcRepKernel {V : Type} (hRep : Measurable (replicas (X := Spin V))) :
    Kernel (Law (Spin V)) (ℕ → Spin V) :=
  ⟨fun G => (replicas G).toMeasure, measurable_subtype_coe.comp hRep⟩

private theorem wc_inner_measurable {V : Type} (hRep : Measurable (replicas (X := Spin V)))
    {F : (ℕ → Spin V) → ℝ} (hF : Measurable F) :
    Measurable (fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure) :=
  (hF.stronglyMeasurable.integral_kernel (κ := wcRepKernel hRep)).measurable

private theorem wc_inner_integrable {V : Type} {F : (ℕ → Spin V) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ σ, ‖F σ‖ ≤ C) (G : Law (Spin V)) :
    Integrable F (replicas G).toMeasure :=
  Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private theorem wc_inner_bound {V : Type} {F : (ℕ → Spin V) → ℝ} {C : ℝ}
    (hC : ∀ σ, ‖F σ‖ ≤ C) (G : Law (Spin V)) :
    ‖∫ σ, F σ ∂(replicas G).toMeasure‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (f := F) (μ := (replicas G).toMeasure)
    (Filter.Eventually.of_forall hC)
  rwa [probReal_univ, mul_one] at h

private theorem wc_outer_integrable {V : Type} (hRep : Measurable (replicas (X := Spin V)))
    {F : (ℕ → Spin V) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ σ, ‖F σ‖ ≤ C)
    (P : Ensemble V) :
    Integrable (fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure :=
  Integrable.of_bound (wc_inner_measurable hRep hF).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun G => wc_inner_bound hC G)

public theorem WCAverageIntegrable : Parisi.WCAverageIntegrableStatement := by
  unfold WCAverageIntegrableStatement
  intro V hRep P F hF C hC
  unfold wcIntegrable
  exact ⟨hF, fun G => wc_inner_integrable hF hC G, wc_inner_measurable hRep hF,
    wc_outer_integrable hRep hF hC P⟩

end Parisi.WindowCoupling.Proofs

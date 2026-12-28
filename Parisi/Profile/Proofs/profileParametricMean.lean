module
public import Parisi.Profile.Statements.Addition

namespace Parisi.Profile.Proofs

open MeasureTheory

private lemma measurable_singletonReal {A T : Type} [MeasurableSpace A] [MeasurableSpace T]
    [MeasurableSingletonClass T] (G : A → Law T) (hG : Measurable G) (τ : T) :
    Measurable (fun a => (G a).toMeasure.real {τ}) := by
  have hs : MeasurableSet ({τ} : Set T) := measurableSet_singleton τ
  have h1 : Measurable (fun μ : ProbabilityMeasure T => μ.toMeasure {τ}) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  have h2 : Measurable (fun a => (G a).toMeasure {τ}) := h1.comp hG
  exact ENNReal.measurable_toReal.comp h2

private lemma integral_eq_sum_real {T : Type} [MeasurableSpace T] [Fintype T]
    [MeasurableSingletonClass T] (μ : ProbabilityMeasure T) (g : T → ℝ) :
    ∫ τ, g τ ∂μ.toMeasure = ∑ τ, μ.toMeasure.real {τ} * g τ := by
  have hi : Integrable g μ.toMeasure := Integrable.of_finite
  rw [integral_fintype hi]
  simp only [smul_eq_mul]

public theorem profileParametricMean : Parisi.profileParametricMeanStatement := by
  intro A T _ _ _ _ G f hG hf
  have key : ∀ a, ∫ τ, f a τ ∂(G a).toMeasure = ∑ τ, (G a).toMeasure.real {τ} * f a τ :=
    fun a => integral_eq_sum_real (G a) (fun τ => f a τ)
  simp only [key]
  exact Finset.measurable_sum Finset.univ
    (fun τ _ => (measurable_singletonReal G hG τ).mul (hf τ))

end Parisi.Profile.Proofs

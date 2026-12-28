module
public import Parisi.Profile.Statements.Kernels

namespace Parisi.Profile.Proofs

open MeasureTheory

private lemma finite_apply_eq_sum {T : Type} [MeasurableSpace T] [Fintype T]
    [MeasurableSingletonClass T] (μ : Measure T) {S : Set T} (hS : MeasurableSet S) :
    μ S = ∑ τ : T, S.indicator (fun _ => (1 : ENNReal)) τ * μ {τ} := by
  rw [← lintegral_indicator_one hS, lintegral_fintype]
  rfl

private lemma map_apply_eq_sum {T : Type} [MeasurableSpace T] [Fintype T]
    [MeasurableSingletonClass T] (μ : Measure T) (g : T → ℝ) {D : Set ℝ}
    (hD : MeasurableSet D) :
    μ.map g D = ∑ τ : T, (g ⁻¹' D).indicator (fun _ => (1 : ENNReal)) τ * μ {τ} := by
  rw [Measure.map_apply (measurable_of_countable g) hD]
  exact finite_apply_eq_sum μ ((measurable_of_countable g) hD)

private lemma indicator_preimage_eq {A T : Type} (f : A → T → ℝ) (D : Set ℝ) (a : A) (τ : T) :
    (f a ⁻¹' D).indicator (fun _ => (1 : ENNReal)) τ =
      ({b : A | f b τ ∈ D}).indicator (fun _ => (1 : ENNReal)) a := by
  by_cases h : f a τ ∈ D <;> simp [Set.indicator, h]

public theorem profileFiniteImage : Parisi.profileFiniteImageStatement := by
  unfold Parisi.profileFiniteImageStatement
  intro A T _ _ _ _ G f hG hf
  have hcoe : Measurable (fun a => (G a).toMeasure) := measurable_subtype_coe.comp hG
  have hsing : ∀ τ : T, Measurable (fun a => (G a).toMeasure {τ}) := fun τ =>
    (Measure.measurable_coe (measurableSet_singleton τ)).comp hcoe
  have hmeas : Measurable (fun a => ((G a).map (f a)).toMeasure) := by
    refine Measure.measurable_measure.2 (fun D hD => ?_)
    have hfun : (fun a => ((G a).map (f a)).toMeasure D) = fun a => ∑ τ : T,
        {b : A | f b τ ∈ D}.indicator (fun _ => (1 : ENNReal)) a * (G a).toMeasure {τ} := by
      funext a
      rw [show ((G a).map (f a)).toMeasure = (G a).toMeasure.map (f a) from rfl,
        map_apply_eq_sum _ (f a) hD]
      exact Finset.sum_congr rfl (fun τ _ => by rw [indicator_preimage_eq f D a τ])
    rw [hfun]
    refine Finset.measurable_sum _ (fun τ _ => ?_)
    exact (measurable_const.indicator (hf τ hD)).mul (hsing τ)
  exact Measurable.subtype_mk hmeas

end Parisi.Profile.Proofs

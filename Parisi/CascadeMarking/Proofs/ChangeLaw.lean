module
public import Parisi.CascadeMarking.Statements.Evaluation

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory

private theorem changeLaw_aux (A B C : Type) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ρ : Measure A) (σ : Measure B) (τ : Measure C)
    (f : A → B) (g : A → C)
    (hf : MeasurePreserving f ρ σ) (hg : MeasurePreserving g ρ τ)
    (F : B → ℝ) (G : C → ℝ) (hF : Measurable F) (hG : Integrable G τ)
    (h : ∀ᵐ a ∂ρ, G (g a) = F (f a)) :
    Integrable F σ ∧ (∫ y, F y ∂σ) = ∫ z, G z ∂τ := by
  have hGg : Integrable (G ∘ g) ρ := hg.integrable_comp_of_integrable hG
  have hFf : Integrable (F ∘ f) ρ := hGg.congr h
  have hFint : Integrable F σ := (hf.integrable_comp hF.aestronglyMeasurable).mp hFf
  refine ⟨hFint, ?_⟩
  have hF' : AEStronglyMeasurable F (Measure.map f ρ) := by
    rw [hf.map_eq]
    exact hF.aestronglyMeasurable
  have hG' : AEStronglyMeasurable G (Measure.map g ρ) := by
    rw [hg.map_eq]
    exact hG.aestronglyMeasurable
  have e1 : (∫ y, F y ∂σ) = ∫ x, F (f x) ∂ρ := by
    rw [← hf.map_eq]
    exact integral_map hf.measurable.aemeasurable hF'
  have e2 : (∫ z, G z ∂τ) = ∫ x, G (g x) ∂ρ := by
    rw [← hg.map_eq]
    exact integral_map hg.measurable.aemeasurable hG'
  rw [e1, e2]
  exact integral_congr_ae (h.mono fun a ha => ha.symm)

public theorem ChangeLaw : Parisi.CascadeMarking.ChangeLawStatement := by
  intro A B C _ _ _ ρ σ τ f g hf hg F G hF hG h
  exact changeLaw_aux A B C ρ σ τ f g hf hg F G hF hG h

end Parisi.CascadeMarking.Proofs
